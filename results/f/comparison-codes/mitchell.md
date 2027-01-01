> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-comparison-codes/mitchell.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A Mitchell predecessor with the same decisions and local theory

Use the original covering maps from [the setup][O]. For a covering with open map $h:V_a\to V_b$, write $\xi=\operatorname{crit}(h)$, $h(\xi)=a$, and let $\nu_h$ be its normal measure on $\xi$ derived at $\xi$. All normal measures here are nonprincipal. Assume $a$ supercompact.

## 1. One measure and one proper predecessor

Suppose a class of the original coverings at $a$ collectively hits every set, allowing the target $b$ to vary. This holds under the unbounded supply of $P_*(a,b)$. By [minimal §6][M] fix a normal measure $\mu$ on $a$ such that the subclass with
$$
                            h(\nu_h)=\mu
$$
still hits every set. This is the version for actual coverings. We make no identification with the measure obtained from minimizing cofinal maps.

For **each** family $\mathcal L$ of at most $a$ subsets of $a$, there is a normal measure $m$ on $a$ such that
$$
             m\in\operatorname{Ult}(V,\mu),\qquad
             X\in m\iff X\in\mu\quad (X\in\mathcal L).
$$
Both measures project from supercompactness at every ordinal. Thus $m$ is strictly below $\mu$ in the Mitchell order even with the entire family of answers prescribed. No oldness is required of the family.

**Proof.** Enumerate the family by $\langle X_j:j<a\rangle$, allowing padding. For $\mu$-almost every $\xi<a$ there is a covering of the fixed subclass with critical point $\xi$ hitting this enumeration. Indeed, given $T\in\mu$, hit the enumeration and $T$ together. The preimage of $T$ belongs to $\nu_h$, so $\xi\in T$. The same argument allows any additional fixed set of data packed into the tuple.

Choose one such $h_\xi$ at each successful index, using Collection and Choice. Write $f(\xi)=\nu_{h_\xi}$, with empty defaults. For $j<\xi$, the preimage of $X_j$ is $X_j\cap\xi$, since $j$ and every member of $\xi$ are fixed. Hence
$$
            X_j\cap\xi\in f(\xi)\iff X_j\in\mu\iff \xi\in X_j.
            \tag{1}
$$
Put $m=[f]_\mu$. In the normal ultrapower this is a normal measure on $a$. The ultrapower contains all subsets of $a$ and is closed under $a$-sequences, so normality and completeness hold externally as well. For any $X\subseteq a$ its representative at this index is $\xi\mapsto X\cap\xi$. This proves agreement by (1).

Each $\nu_{h_\xi}$ projects from supercompactness at every ordinal by the trace argument of [minimal §6][M]. The same holds of $\mu$ by transfer to arbitrarily high targets. Now take **any** supercompactness ultrapower $j:V\to N$ projecting to $\mu$. We have
$$
                              j(f)(a)=m.                             \tag{2}
$$
Indeed $j(f)(a)$ is a normal measure on $a$ there. For any actual $X\subseteq a$, test it using $j(X)\cap a=X$. The answer is exactly the $\mu$-decision on $\{\xi:X\cap\xi\in f(\xi)\}$. In particular no assumption that a factor map fixes all sets of rank $a+2$ is needed. By elementarity $N$ sees $j(f)(a)$ projecting at every ordinal. For any prescribed index choose $j$ with closure large enough to compute all tests at that index correctly. This proves the assertion about $m$ in $V$. Strictness follows from well-foundedness, recalled in §4. $\square$

In particular for the old family $A_y$ of [decisions][D] we have $B_m=B_\mu$. One can equally impose agreement on **all** old subsets of $a$ for any one designated family $B_a$, since it has size $a$.

## 2. A local test with an old code

Fix any old list $\langle X_j:j<a\rangle$ of subsets of $a$, meaning that its tagged code is old. Let $T$ consist of inaccessible $\xi<a$ carrying a normal measure $n$ on $\xi$ which projects from supercompactness at every ordinal in $[\xi,a)$ and satisfies
$$
                X_j\cap\xi\in n\quad\Longleftrightarrow\quad
                          \xi\in X_j\qquad(j<\xi).
$$
Then $T\in\mu$ by (1). Also $T$ is old. Both the test and the choice of the first such $n$ under the old well-order of $V_a$ are definable over $V_{s(a)}$, and all bounded projection tests are correct there. This produces an old code for one sequence of local measures. Its value in the normal ultrapower agrees with $\mu$ on the list, by the last equivalence. For this least choice we only required projections below $a$.

For the family $A_y$ take an old enumeration of $\mathcal P_r(a)$ in type $a$ and shrink $T$ to the club where the initial segment of the enumeration covers all indices in $V_\xi$. Here $r$ is the critical point of the **designated** covering $H$ in [decisions][D], independent of the varying $\xi$. For $\theta\in H(T)$ above $\sigma=\sup h\,''a$, with $h=H|V_a$, every $h(y)$ for $y\in\mathcal P_r(a)$ lies below rank $\theta$. Higher truth therefore gives one local normal $n_\theta$ on $\theta$ such that
$$
        C_\theta=\{y:H(A_y)\cap\theta\in n_\theta\}.
$$
Under failure of $W(r,a)$ these are still weakly nonstationary families by [decisions §2][D]. The test represents each side by local measures. It does not exchange the decisions across $H$.

## 3. Preserving the full local theory

There is more freedom in §1 if the representing sequence need not be old. Given **any** $d\subseteq V_a$, we may additionally preserve the entire first-order type of $\mu$ over $V_a\cup\{a,d\}$ in $V_{s(a)}$. Explicitly, for every formula and every finite tuple $z$ of members of $V_a$,
$$
 V_{s(a)}\models\varphi(a,d,\mu,z)
        \quad\Longleftrightarrow\quad
 V_{s(a)}\models\varphi(a,d,m,z).                                    \tag{3}
$$
One may include an external enumeration of the whole designated $B_a$, by coding its membership relation in $d$. Each of its $a$ entries is definable from this code and an ordinal below $a$, and the family itself is definable as the range. The same coding includes any $a$ prescribed subsets of $V_a$.

To prove this, include $d$ and $s(a)$ among the targets to be hit in §1. This ensures $s(a)<b$ at the chosen coverings. With $s(t)$ denoting the least inaccessible $u>t$ for which $V_t\prec V_u$, we have
$$
              h_\xi(s(\xi))=s(a),\qquad h_\xi(d\cap V_\xi)=d .
$$
For the first equality use correctness of the definition below $b$, elementarity and correctness below $a$. For the second use the presence of $d$ in the range, the inverse image of $V_a$, and pointwise fixation of $V_\xi$. Consequently for each fixed $z$ as in (3), at almost every $\xi$,
$$
 V_{s(\xi)}\models\varphi(\xi,d\cap V_\xi,f(\xi),z)
        \quad\Longleftrightarrow\quad
 V_{s(a)}\models\varphi(a,d,\mu,z).
$$
Take a supercompactness ultrapower projecting to $\mu$ with closure at least $|V_{s(a)+\omega}|$. At index $a$ the left-hand side becomes the right side of (3), by (2), $j(d)\cap V_a=d$, and correctness through $V_{s(a)}$. This proves (3). The argument also works for other ranks specified absolutely from the endpoint, for example $V_{a^+}$.

Thus every commitment expressible in this designated rank using the retained parameters survives. This includes assertions about lower maps and measures that can actually be formulated there. A class quantifying over the original coverings to unboundedly high targets is a different requirement.

## 4. Why the descent does not automatically repeat

In (3) choose $d$ to code the entire designated $B_a$. Then **no sequence representing $m$ as in §1 can have an old code**. More generally no such sequence can be definable in $V_{s(a)}$ from the retained parameters alone.

Here are details of the well-foundedness argument. If $t$ is measurable, $z$ is a normal measure on $t$, and $F$ is a sequence of length $t$ which is a normal measure on $\xi$ at $z$-almost every $\xi$, put
$$
      A_F(z)=\{X\subseteq t:\{\xi<t:X\cap\xi\in F(\xi)\}\in z\}.
$$
Otherwise leave the operation undefined. Its value is a normal measure in $\operatorname{Ult}(V,z)$ by the calculation of §1. Conversely every normal measure there on $t$ is represented this way by Łoś, taking defaults off the successful set. We can always use a sequence with values in $V_t$.

There is no infinite sequence of normal measures with each next one in the ultrapower by the preceding one. Otherwise take the least $t$ admitting such a sequence, and record the representing functions for all its steps. In the ultrapower by the first measure, all those functions are present by closure under $t$-sequences and inclusion of $V_t$. The second measure is present, and each later one is recovered by the displayed formula, which is absolute since the ultrapower has all subsets of $t$. The normality tests are correct there too. Thus the tail witnesses the same failure at $t$ in the ultrapower, contradicting elementarity of minimality since the image of $t$ is larger than $t$.

Now suppose $F$ were definable as above and $m=A_F(\mu)$. All finite iterations of this partial operation are correctly tested in $V_{s(a)}$. For each natural number $k$, existence of $k$ steps starting at $\mu$ implies existence of $k$ steps starting at $m$ by (3). Prepending the step from $\mu$ gives $k+1$ steps. By induction all finite iterates exist, and uniqueness gives an infinite descending sequence, a contradiction.

**Multiplicity.** For each fixed $d,\mathcal L$ in §§1 and 3 there are at least $a^+$ distinct predecessors satisfying all those requirements together. Given a list of at most $a$ earlier ones, take one representing sequence for each, with values in $V_a$. Enlarge the parameter code to include those sequences as well as the original data. Apply §§1 and 3 again. Each listed sequence is now definable with the enlarged code and its index. The result just proved excludes all the listed measures as the new predecessor. This argument produces many predecessors of one measure, without assuming comparability between the predecessors.

The old choice in §2 can therefore preserve a fixed list of answers, but cannot serve as the witness to (3) when its own code is among the retained parameters. We have neither obtained an old code for $B_\mu$ nor a measure on the higher endpoint agreeing through $H$ on that list.

[M]: ../lift-barriers/minimal.md
[D]: ../lift-barriers/decisions.md
[O]: ../rank-and-extensions/factor.md
