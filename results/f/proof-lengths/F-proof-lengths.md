> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-proof-lengths, commit 98d4f597c2c3, path jobs/2026-12-27-f-proof-lengths/F-proof-lengths.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 7 links remapped. Not peer reviewed.

# How many marks make F hard to prove?

Research note · 27 December 2026 · [Project criteria](../../../method/criteria.md)

Write $F_k$ for the assertion that a table for $k$ marked levels exists. The question is how long a proof of $F_k$ must be when the prover can use any argument available in the chosen theory.

**Two answers, with different qualifications**

* I get a concrete proof-length lower bound at **seven** marks for elementary arithmetic. In the sequent calculus below, even $10^{100}$ symbols do not suffice. The four-mark example fits easily under the same budget with the stated convention for finite calculations. This puts the first crossing of that budget in $\{5,6,7\}$ if F is true. The argument gives a lower bound on any proof whether or not one assumes F.
* For **ZFC**, the project's proposed reflection lower bound implies a much stronger kind of jump infinitely often. Even the length of the shortest proof for the next instance can exceed the length of the previous proof raised to itself, or a vastly larger computable budget. The argument gives no small index for such a jump.

These are paper arguments. I have not formalized them in Lean. The first is independent of the project's proposed reflection theorem. A close precedent for the question is [Goucher and hzy's fixed-instance work](https://github.com/apgoucher/q5_bounds) on the first classical Laver table of first-row period at least 32. Its lower bound concerns a different finite problem.

## 1. The question and the proof convention

A finite table has an element $e$ and satisfies
$$
e*x=x,\qquad x*e=e,\qquad x*(y*z)=(x*y)*(x*z).
$$
With $L_x(y)=x*y$, require $x\le y$ iff $L_x^3(y)=e$ to be a total preorder. Write $\delta(x)$ for its equivalence class. Mark $k$ distinct levels below $\infty=\delta(e)$. For each three marks $a<b<c$ require a row $x$ with the successive levels of $x,x*x,x*(x*x)$ equal to $a,b,c$. For each four $a<b<c<d$ require such a row also sending every label of level below $c$ to a level below $d$. The row may depend on all four marks. See the [project definition](../full-domain-triples/README.md#the-finite-question).

Take $F_k=\exists w\,C(\bar k,w)$ with $C$ bounded in the language $0,1,+,\times,2^x,\le,=$ and the code $w$ at least the number of labels. For definiteness one can let $w$ bound the carrier size $s\ge1$, the identity, and two integers coding the operation and mark representatives. Use $s$ bits per entry, in row-major order starting at the low end. Require entries below $s$. Read a field at index $i$ by writing the integer as
$$
u\,2^{s(i+1)}+v\,2^{si}+r,\qquad v<2^s,\quad r<2^{si}.
$$
The quotient, field and remainder can all be bounded by $w$. Check the displayed laws, the preorder, the marked order and the two requirements with quantifiers over labels and mark indices. This fixes the sort of literal bounded encoding being used. The large-case proof applies to every such bounded checker whose successes code actual tables of at most $w$ labels.

**Calculus.** Use ordinary tree-like first-order LK as in [Buss, §§1.2.5, 2.3 and 2.4.2](https://www.math.toronto.edu/swastik/courses/logic-S23/buss-proof-theory.pdf#page=37), with atomic identities and arbitrary cuts. Put the finitely many used arithmetic and equality axioms on the left of the final sequent and $F_k$ on the right. Count all symbols, including formulas, terms, axioms and rule applications, with abbreviations expanded. Numerals may use binary Horner terms built from $1+1$, multiplication and addition. Use ordinary bounded quantifiers expanded with guards. This makes both the number of logical inferences and the maximum cut depth at most the total length.

Elementary arithmetic here has exponentiation and bounded induction, presented by true universal closures of bounded formulas. Use the finite initial-segment form of induction, with the endpoint universally quantified. One can allow all true closed bounded calculations as axioms for convenience. This extra convention gives decidable axiom checking and changes proof lengths. In fact the lower bound below allows **any** true universal closures of bounded formulas as assumptions, even if supplied for free apart from their written length. It thus covers the indicated elementary arithmetic with or without the extra convention.

For four marks use the [31-label table](../../../lean/cardinals/Cardinals/Triples/Small.lean) obtained by deleting 1 from the classical table modulo 32. The representatives $3,2,4,16$ have levels $0,1,2,4$. In increasing lexicographic triple order the rows are $17,13,3,2$. I checked the entries, all distributivity equations, the three-step comparison and those witnesses. Renumber the labels $0,\ldots,30$. Taking $w=2^{31^3}$ suffices with the coding above. The ground calculation $C(\bar 4,\bar w)$, followed by existential introduction, fits comfortably under the budget with the calculation convention. Here the ground formula goes on the left. Expand its identity sequent recursively on the connectives before existential introduction. The identity expansion has at most one leaf per atomic occurrence, with polynomial overhead for copying contexts. Deleting marks gives the smaller cases. The repository also contains a PA derivation for four in its own encoding.

## 2. Why seven marks force so many levels

Write $E(0)=1$ and $E(n+1)=2^{E(n)}$. I claim that every seven-mark table has more than
$$
                         E(E(E(15)))
$$
ordinary levels. The three calls to $E$ are nested evaluations of a tower-height function.

### Transport

Here are the underlying level facts. Put $U_x=L_x^3$. Endomorphisms $J$ preserving $e$ satisfy $JL_x=L_{Jx}J$ and preserve the preorder. Reflexivity gives $U_xx=e$, whence $U_xL_x=U_x$ and $U_x^2=U_x$. Also $x\le y$ iff $U_xU_y=U_x$, by transport and by evaluating the equality at $y$.

For $x<y$, set $v=U_yx\ne e$. Then $U_yv=v$, so $v<y$. Hence $U_v=U_vU_y=U_yU_x$, giving $U_vx=U_xv=e$. Thus $v$ ties with $x$. Whenever $Jx\ne e$, we have $U_{Jy}Jx=Jv\ne e$ because $Jv$ ties with $Jx$ and only $e$ is at the top. Consequently the action increases strictly until saturation. On a finite chain this implies that no level moves down. Since $U_y$ fixes levels below $\delta(y)$ and kills all others, $L_y$ fixes those lower levels and strictly raises each ordinary level at or above $\delta(y)$.

Write $x(i)$ for the action on levels. A row starting at $a$ and sending $a$ to $b$ and $b$ to $c$ is denoted $a\to b\to c$. Applying a translation $J$ to the row transports this trajectory to its images whenever the last image is ordinary. This follows from $JL_x=L_{Jx}J$. The same holds for the inequalities below. No image needs to be marked.

### Two doubling rules

The following adapts [Dougherty, §2](https://arxiv.org/pdf/math/9205202) and [the project's growth argument, §5](../full-domain-triples/drafts/huge-P-variants.md). The seven-mark initialization below uses the unmarked levels directly.

* A **step at base $a$** from $s$ to $t$ is a row $a\to s\to t'$ with $t'\le t$. A chain is a succession of such steps at a common base. Its length counts steps.
* A **crossing over $a,b$** from $s$ to $t$, where $a<b<s<t$, is a row starting at $a$ with $x(a)=b$ and $x(s)\le t$. Necessarily $x(b)>s$, since otherwise $x^3(a)\le x(s)<\infty$.

The last endpoint of either can be enlarged. Suppose a list starts at $p$, ends at $s$, and consists either of steps with a fixed base below $p$ or of crossings with both fixed levels below $p$. A step at base $p$ from $s$ to $t$ doubles the list. Append the image of the whole list under that row, identifying its new start with $s$ and enlarging its last bound to $t$. The row fixes the lower base or bases. The image is ordinary throughout. Iterating over $L$ steps at $p$ multiplies list length by $2^L$. In particular the first member of the old list and its first endpoint stay in place.

### A lower chain produced by crossings

Suppose there are $m$ successive crossings over $a,b$ on
$c=s_0<s_1<\dots<s_m$, and triples $a\to b\to c$ and $b\to c\to s_1$. Then there is a chain at $b$ from $c$ to $s_m$ of length
$$
A(1)=1,\qquad A(i+1)=A(i)+2^{A(i)}.
$$
Start with the second triple. If the chain so far has length $L$ and ends at $s_i$, the first triple doubles along it into a chain at $a$ from $b$ to $s_i$ of length $2^L$. Apply the next crossing row to this entire chain. The base becomes $b$, the start is strictly above $s_i$, and the end is at most $s_{i+1}$. Enlarge the old last step to the new start and append. This proves the recursion.

Consequently, given a crossing over $a,b$ from $c$ to $p$, triples $a\to b\to c$ and $b\to c\to p$, and a chain at $c$ from $p$ to $t$ of length $L$, we obtain a chain at $b$ from $c$ to $t$ of length $A(2^L)$. Indeed, double the crossing along the chain, then use the preceding paragraph.

### Five and six marks

At four marks the choice $0,1,2,4$ makes the extra test automatic for the one quadruple. At five consecutive marks of the marked set $a<b<c<d<p$, the row $X$ for $(a,b,d,p)$ must send $c$ strictly between $d$ and $p$. Hence it forces an unmarked output $v=X(c)$. In particular $X$ is a crossing over $a,b$ from $c$ to $p$.

Add a sixth mark $q$. Transport $a\to b\to c$ by $X$ to get $b\to d\to v$. Prepend $b\to c\to d$ to obtain two steps at $b$ from $c$ to $v<p$. The row $Y$ for $(b,c,p,q)$ turns those into two steps at $c$ from $p$ to $Y(v)<q$. Using the crossing $X$ in the chain construction gives $A(4)=2059$ steps at $b$ from $c$ to $q$ after enlarging the endpoint. Double $a\to b\to c$ along them for $2^{2059}$ steps at $a$. Each step at $a$ at least doubles distance from $a$, by strict increase on the entire interval from $a$ to the start of that step. Thus **six marks already force more than $2^{2^{2059}}$ ordinary levels**. This estimate alone is far too small for the proof-length argument in §3.

### Starting the recursion with seven marks

Name the marks $a<b<c<d<p<q<r$. Choose three full-domain rows using the following quadruples.

| Row | Triple | Inputs with the indicated bound |
|---|---|---|
| $X$ | $a\to b\to d$ | $X(i)<p$ for $i<d$ |
| $Y$ | $b\to c\to p$ | $Y(i)<q$ for $i<p$ |
| $Z$ | $c\to d\to q$ | $Z(i)<r$ for $i<q$ |

Thus $X$ is a crossing over $a,b$ from $c$ to $p$. The row $Y$ is a crossing over $b,c$ from $d$ to $q$.

The key point is that $u=Y(d)$ satisfies $p<u<q$. Apply $Y$ to the triple $b\to c\to d$ to obtain $c\to p\to u$. Prepend $c\to d\to p$. This gives two steps at $c$ from $d$ through $p$ to $u$. Apply $Z$ to **both** steps. The result is a chain at $d$ from $q$ through $Z(p)$ to $Z(u)<r$. Full domain at the new, unmarked input $u$ makes the second step available. Enlarge the last endpoint to $r$.

Double the crossing $Y$ along these two steps to give four consecutive crossings over $b,c$ on
$$
                       d,\ q,\ s_2,\ s_3,\ r .
$$
For clarity, the first doubling appends the image from $q$ to $Z(p)$, and the second appends the image of both existing crossings, ending at most at $r$.

Now use the triple $c\to p\to q$ to start a chain at $c$ from $p$ to $q$. Use the **last three** of the four crossings to extend it. At length $L$ and endpoint $t$, the consequence of the preceding subsection using $X$ yields a chain at $b$ from $c$ to $t$ of length $A(2^L)$. Transport this chain by the next crossing over $b,c$. Its base becomes $c$, its start exceeds $t$, and its end is at most the next endpoint. As above, enlarge the previous last step and append. Thus the lengths through $q,s_2,s_3,r$ are
$$
L_1=1,\qquad L_{i+1}=L_i+A(2^{L_i})\quad(1\le i<4).
$$
One last use of $X$ gives a chain at $b$ of length $A(2^{L_4})$.

Since $A(m)\ge E(m-1)$ for $m\ge1$, we have
$$
 L_2=4,\quad L_3=4+A(16)\ge E(15),\quad
 L_4\ge E(L_3)\ge E(E(15)).
$$
Also $A(2^{L_4})\ge E(L_4)$.
A chain of length $l$ has $l+1$ distinct ordinary endpoints including its start. This proves the width bound.

## 3. Turning width into a lower bound on *all* proofs in elementary arithmetic

Let $B=10^{100}$. Suppose an LK proof as in §1 has at most $B$ symbols. The following deliberately loose witness bound is enough for any conclusion $\exists w\,C(\bar k,w)$ of the stated form.

**Eliminate cuts.** Buss's [Theorem 2.4.2](https://www.math.toronto.edu/swastik/courses/logic-S23/buss-proof-theory.pdf#page=37) gives a cut-free proof with $m$ strong inferences, where
$$
 m < 2_{2B+2}^{B} < E(4B),\qquad 2_0^x=x,\quad 2_{i+1}^x=2^{2_i^x}.
$$
This counts logical and cut inferences, including quantifier rules. It does **not** directly bound the sizes of terms in the resulting proof. We need the next step.

**Shorten terms.** Read the cut-free tree from the endsequent toward its leaves. Give eigenvariables fresh, distinct names, treating them as rigid parameters. At each $\forall$-left or $\exists$-right inference put a fresh unknown in place of the instantiation term, the same unknown at every substituted occurrence in that inference. Propagate these templates toward the leaves. Contraction going upwards copies a template. Other structural rules permute or delete occurrences. Rename bound variables apart. An atom at a leaf is now an endsequent subformula with variables replaced by single parameters or unknowns. No instantiation term has yet been expanded.

At every atomic identity leaf equate the corresponding arguments of its two atoms. There are at most $m+1$ leaves, each contributing at most $2B$ term nodes from the two templates. The old proof solves these equations. To see the depth bound directly, identify nodes required equal, repeatedly identifying corresponding children of identical function symbols at identified nodes. A clash or directed cycle through function nodes would exclude the original finite solution. The resulting acyclic graph, with unconstrained unknowns assigned zero, gives a solution of depth at most $2B(m+1)+1$. Unknowns absent from the equations may also be zero. A rigid eigenparameter appearing in this solution is forced there by the equations, so it occurred in the old solution at that position. Thus the new terms respect eigenvariable scopes. Equivalently, this is first-order unification with the remaining free choices set to zero. For background see [Buss, §§2.5–2.6](https://www.math.toronto.edu/swastik/courses/logic-S23/buss-proof-theory.pdf#page=54).

After insertion even a term inside a formula has depth at most $D=10(B+1)(m+1)$, allowing for the original term around it. This argument uses pure LK with equality axioms on the left, so syntactic identities are the only leaf constraints.

**Find a small witness.** Follow one branch from the conclusion toward an identity. Keep the formulas on the left true and those on the right false in the standard naturals, with just one exception. Treat the displayed existential goal and its copies as false until some instantiation supplies a true matrix. Propositional inferences always admit a premise preserving this condition. An instantiation uses its actual term. If that inference opens a copy of the goal and the instance is true, stop with this witness. Otherwise maintain the condition.

At an eigenvariable inference we must choose a witness for a true existential on the left or a counterexample to a false universal on the right. Every such choice is bounded by a term. Indeed, the unbounded universal prefixes on the left use instantiation, and so does the unbounded existential goal on the right. All remaining quantifiers come with guards. For a true $\exists i(i\le t\land D(i))$ or false $\forall i(i\le t\to D(i))$ the chosen value can be at most $t$. This works also for bounded subformulas that have changed sides. An identity leaf is impossible with the required truth values, so some goal instantiation succeeds.

Starting with the bound $4$, each term operation on values bounded by $v\ge4$ gives at most $2^v$. Each new choice or instantiation therefore costs at most $D+1$ further exponentiations. Free parameters without a prescribed value may be zero. There are at most $m$ quantifier inferences on the branch. A generous bound on the witness is
$$
 w\le E\big(4+(m+1)(D+1)\big)< E(E(5B)).
$$
For the last inequality, $m<E(4B)$ and the polynomial $4+(m+1)(10(B+1)(m+1)+1)$ is already less than $E(4B+1)$.

**Contradiction.** Since $5B<E(15)$, §2 gives more ordinary levels than the entire numerical code allowed by this proof. A proof of length at most $B$ is impossible. The same argument applies to any larger number of marks by keeping seven of them.

The theory matters. Full PA allows induction with unbounded quantifiers. These permit eigenvariable choices for which the small-witness argument gives no bound. The seven-mark calculation alone supplies no comparable PA or ZFC proof-length lower bound.

## 4. What the proposed reflection bound would imply for ZFC

Let $T=\mathrm{ZFC}$ and $U=\mathrm{ZFC}+$ “there is an inaccessible cardinal.” Write $R(V)$ for uniform arithmetic $\Sigma^0_1$ reflection for a theory $V$. It says that if $V$ proves an assertion of the form “there is a number passing this bounded check,” then such a number exists. We need the following hypotheses.

1. F is true in the standard natural numbers.
2. $\mathrm{PA}+F\vdash R(U)$.

The second is a **conditional input** from the project's [lower-bound audit, L3 and the Mahlo fallback](../full-domain-triples/reports/F-lower-bound-audit.md). It is enough to reflect the weaker theory $U$ above. The proof here does not certify the audit. We also use $U\vdash R(T)$, since $V_\kappa$ for an inaccessible $\kappa$ is a set model of ZFC with the same natural numbers.

Use a fixed ordinary effective proof calculus with finitely many strings of each length and primitive recursive proof checking. Let $p(k)$ be the shortest $T$-proof length for $F_k$, and $w(k)$ its least successful numerical table code. Both exist by hypothesis 1 and formal verification of finite calculations. Use a formula for $F_k$ that is uniformly $\Sigma^0_1$, compiling exponentiation into a computation witness if necessary.

**Consequence.** For every fixed increasing computable function $g$ provably total in $U$, there are infinitely many $k$ for which
$$
          \min_{j>k}p(j)>g\big(k+p(k)+w(k)\big).
$$
In particular the next proof can cost more than a tower of twos whose height is the preceding shortest proof length. Taking $g$ to be a huge constant plus a fast-growing function compares even to brute-force verification of the previous table. The minimum over later indices prevents isolated easy larger cases from circumventing the budget at such a jump.

**Proof.** Otherwise, beyond some standard $K$, the following assertion $\pi$ holds. For every $k\ge K$, every $T$-proof $P$ of $F_k$ and every successful code $w$ for $F_k$, some $T$-proof of some $F_j$ with $j>k$ has length at most $g(k+|P|+w)$. This follows by monotonicity from the failure of the strict inequality at every $k\ge K$.

We may take $\pi$ to be $\Pi^0_1$. Universally quantify over completed computation traces for $g$ and use the output as the bound for a finite search over proof strings. The later numeral is read from the final formula of the proof. Any additional primitive recursive checks can be expressed with computation traces. A failure has a finite verifiable certificate. Totality of $g$ in $U$ recovers the intended budget assertion there.

Now $U+\pi$ proves F. Start with the actual finite witness and proof for $K$. Given $F_k$ and the existence of a $T$-proof of it, use $\pi$ to get a $T$-proof for a larger index. Uniform reflection for $T$ gives a genuine table at that index. Delete marks to obtain $F_{k+1}$. One can also construct a $T$-proof of $F_{k+1}$ by composing the proof just obtained with monotonicity, or by formalized $\Sigma^0_1$ completeness. These steps are uniform, so induction and deletion of marks cover every index.

By hypothesis 2, $U+\pi$ now proves $R(U)$. But $R(U)$ together with $\pi$ implies $\mathrm{Con}(U+\pi)$, because a contradiction would give a $U$-proof of the $\Sigma^0_1$ sentence $\neg\pi$. The theory $U+\pi$ is consistent by the very same argument externally, since hypotheses 1 and 2 give actual $R(U)$ and $\pi$ was assumed true. This contradicts Gödel's second incompleteness theorem. $\square$

The use of a second theory is important. Mere unprovability of $\forall k\,F_k$ does not give this conclusion. For PA proof lengths the same reasoning works with $T=\mathrm{PA}$ and $U=\mathrm{ZFC}$, assuming only the project's reflection bound for ZFC and truth of F.

## 5. What remains

The [upper derivation](../../../lean/cardinals/Cardinals/Triples/TwoHuge.lean) uses **one 2-huge cardinal**. Once its fixed proof is available, each new instance costs just numeral substitution and a fixed amount of logic, with the usual translation to arithmetic. This is a uniform upper bound on proof length. I have not counted the symbols in a fully expanded set-theory proof.

The [triples-only construction](../../huge/overlapping-triples/2026-12-26-huge-elementary-8/README.md) helps distinguish the mechanism. Without full domain, even if $Y$ survives at $d$, the row $Z$ need not survive at $Y(d)$. This breaks the two-step chain used above. The older construction for triples alone gives no seven-mark proof of F.

**Continue.** The concrete open tasks are to settle five and six under the same convention, and to bound the proof length at a specified small index in PA or ZFC. For the latter, a sufficient lemma would say that a table of minimum width for that index forces every sufficiently short proof of an existential bounded statement in the chosen theory to have a witness below that width. Applying it to the table-existence sentence itself gives a contradiction. The project’s uniform reflection argument does not yet provide this finite estimate. A related general technique appears in [Freund, *Proof lengths for instances of the Paris–Harrington principle*](https://arxiv.org/abs/1601.08185).

