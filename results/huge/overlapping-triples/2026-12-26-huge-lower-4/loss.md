> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-lower, commit 941b85baaf60, path jobs/2026-12-26-huge-lower-4/loss.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# A distinction that vanishes on the second application

[Preservation results](README.md) · [Earlier transfer theorem][copy] · [Standalone checker](loss.py)

A genuine crossing can be **injective on an entire prefix on its first application, then identify two of those labels on its second application**. This occurs even after quotienting by every test expressible by a term with parameters, in a table realizing four marked levels. The lost pair agrees on all right tests. One fixed test using both sides separates the pair at the start and after the first application.

## 1. The example

Use a subalgebra of the classical Laver table of size $2^{18}$, with $e=0$. The [checker](loss.py) specifies the recursion and verifies the laws directly on the subalgebra. Generate it from

$$
w=261647,\quad x=65776,\quad a=262092,\quad b=262124,\quad
c=255,\quad t=260096.
$$

This gives 120 elements. The levels of nonzero residues are their 2-adic valuations. Keep the original numbering, so the proper levels are $0,2,4,6,8,10,11,12,13,14,15,16,17$. The four marks $0,4,8,17$ have the following witnesses.

| Label | Trajectory |
|---|---|
| $w$ | $0\to4\to8$ |
| $(x*x)*w$ | $0\to4\to17$ |
| $x*w$ | $0\to8\to17$ |
| $x$ | $4\to8\to17$ |

Write $U_i$ for the cut at level $i$, given by cubing a left translation at $i$, and $A_i=U_i[A]$. The earlier and later parts of the overlapping triples meet at 4 and 8. The prefix through 4 is $A_6$ and the prefix through 8 is $A_{10}$. We have

$$
a,b\in A_6,\qquad U_4 a=U_4 b=262140,\qquad x*A_6\subseteq A_{10}.
$$

The last containment matters. Clipping immediately above the intermediate level leaves the first images unchanged. The endpoint 17 is already the last proper level.

Use the same test $H(z)=(c*z)*t$ throughout. The two inputs on each line have **identical full left rows**, so even their first products with each fixed right argument agree as actual labels. The final two columns give the levels of the mixed test.

| Applications of $L_x$ | Left input | Right input | Common mask | $d(H(L_x^j a))$ | $d(H(L_x^j b))$ |
|---:|---:|---:|---|---:|---:|
| 0 | 262092 | 262124 | $(0,4)$ | 13 | $\infty$ |
| 1 | 261372 | 261884 | $(0,8)$ | 17 | $\infty$ |
| 2 | 131068 | 131068 | $(0,17)$ | $\infty$ | $\infty$ |
| 3 | 262140 | 262140 | $(0)$ | $\infty$ | $\infty$ |

For example, the mask of $c$ is $(8,10,12,14,16)$. The input $t$ is at level 11, in a gap of this mask. After one application of $x$, the two labels $c*(x*a)$ and $c*(x*b)$ have masks $(0,2,4,6,8,16,17)$ and $(0,2,4,6,8,16)$ respectively. The probe at 11 sees exactly the extra entry. Testing only on arguments of the form $c*y$ would miss the distinction by left distributivity.

The full table has 100 classes for right tests and 103 for arbitrary term tests. The latter is a congruence, so we can work in the 103-element quotient. In that quotient the sizes of $A_6,L_x[A_6],L_x^2[A_6],L_x^3[A_6]$ are $7,7,6,3$. Thus the first map on this prefix is injective and the second loses exactly the indicated pair. This example uses extra generators beyond the two consecutive witnesses. It does not settle injectivity under a restriction to the subalgebra generated only by those two witnesses.

## 2. Which tests survive a given action?

Write $u\sim_R v$ for agreement of the levels after every finite sequence of common right multiplications, including the empty sequence. Write $u\sim v$ for agreement of all one-variable term tests with parameters. Testing equality to $e$ suffices for reading a level by comparison.

Let $M$ be the monoid of actual left translation functions, including the identity. Products mean composition with the rightmost factor applied first. Define

$$
D(a,b)=\{G\in M:G(a)\not\sim_R G(b)\}.
$$

For a word $F\in M$, the following is an exact criterion on the original, possibly unreduced table.

$$
\boxed{F(a)\not\sim F(b)\quad\Longleftrightarrow\quad D(a,b)\cap M F\ne\varnothing.}
$$

Indeed, every composition of translations equals a single translation. Rewrite a pair $(u,v)$ as $(u*v,u)$ by left distributivity. Until one label is $e$, the sum of the two level indices increases at least every second rewrite. Each action fixes lower levels and strictly raises its own level and higher visible inputs. Once $e$ occurs, drop the identity factor. This also proves the permutativity condition used in [Van Name, Definition 2.52 and Theorem 2.53][VN].

For completeness, a term can be tested by changing one occurrence of its variable at a time. Along the path from that occurrence to the root, every left translation can be moved before the right multiplications by $u*(v*z)=(u*v)*(u*z)$. The resulting test is a left word followed by a right test. Conversely every such test is a term with parameters. This proves the criterion by substituting $F(a),F(b)$.

In §1 the count of surviving functions is particularly small. All counts here are **before** quotienting and count distinct functions, even when several labels implement the same function.

| $j$ | Size of $M L_x^j$ | Size of $D(a,b)\cap M L_x^j$ |
|---:|---:|---:|
| 0 | 109 | 9 |
| 1 | 57 | 1 |
| 2 | 26 | 0 |
| 3 | 25 | 0 |

The sole survivor at step one is $L_c L_x=L_{61695}$. On the first pair of images, $c$ is the unique label after whose left action right tests can distinguish the two inputs. This gives a finite way to locate the loss without guessing a test length.

## 3. A necessary condition above the endpoint

Work in the quotient by all term tests so that cuts are canonical, as proved in the [earlier note, §1][copy]. Write $i^+$ for the next actual level, possibly $\infty$, and set $U_\infty=1$. Take $x:p\to q\to r$ and set

$$
F=U_{r^+}L_x^2.
$$

This retains the endpoint, deleting only higher outputs. Suppose $a,b\in A_{p^+}$ with $U_p a=U_p b$ and $a\sim_R b$. If $F(a)\ne F(b)$, then

$$
\boxed{\text{some }G\in D(a,b)\cap MF\text{ satisfies }r<G(p)<\infty.}
$$

In particular, any distinction that needs a left test can survive this second application only if a distinguishing action on the original pair moves $p$ strictly beyond $r$. This can be tested even when $r$ is far below the last proper level.

Here are the details. The map $F$ fixes $A_p$ pointwise, sends $p$ to $r$, kills levels strictly above $p$, and satisfies $U_r F=U_p$. For the last identity, clip $x$ at $r$. The resulting row sends $p$ to $q$ and kills $q$. Its square as a function kills its multiplier, and hence equals its cube $U_p$. Transport through $U_r$ gives the identity.

First, $F(a)\sim_R F(b)$. For $z\in A_{p^+}$ below $p$, the label $F(z)$ kills level $p$. Indeed the predecessor of $p$ is fixed by $F$ and $z$ sends this predecessor either to $p$ or to $\infty$. Thus $F(z)$ sends it to $r$ or $\infty$, and $F(z)$ is clipped just above $r$. Consequently

$$
F(z)*y=F(z)*U_p y=F(z)*F(y)=F(z*y).
$$

Here $U_p F=U_p$ as well. Right descendants before the first identity stay in the same prefix by clipping. At level $p$ within that prefix they are cuts, whose images are cuts at $r$ and agree on every subsequent right test. This proves the assertion by following both tests together until reaching such a cut or the identity. For $p$ minimal only the cut and identity cases occur.

Now a separating word must take the form $G=L_h F$ for some $h$ by §2. If $d(h)>r$, it fixes $A_{r^+}$ pointwise, leaving right-equivalent images. If $h(r)=\infty$, then $L_h U_r=L_h$ and $G=L_h U_p$, giving equal outputs. In all other cases $r<h(r)=G(p)<\infty$, proving the bound.

In §1 the original distinguishing functions send 4 to 12 or 16. The first application leaves just the one sending it to 16. There is no room for such a function after the second application reaches 17. The example realizes the loss as literal equality even before taking the quotient.

**Remaining question.** How much of this extra information can be forced by the consecutive witnesses themselves as the number of marks grows? The right-test preservation theorem in the [main note](README.md) avoids the obstruction because its distinguishing words need no preliminary left action.

[copy]: ../2026-12-26-huge-lower-3/copies.md
[VN]: https://arxiv.org/pdf/1812.02761#page=32
