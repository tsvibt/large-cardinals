> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-28-f-rank-and-extensions/crossings/quotients.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A finite set of level tests survives in one factor

28 December 2026 · Paper proof · [Local maps](local-maps.md) · [Product theorem](products.md)

## 1. Statement

Take any set-indexed family of algebras $A_i$ with the operation $*$ and named $e$. Assume $e*x=x$, $x*e=e$. Each factor has a linearly ordered set of levels $\delta_i$, with top occupied by $e$ alone. Use a common integer $m\ge3$, and assume in each factor
$$
 D(x,y)=L_y^m(x),\qquad
 \begin{cases}
 D(x,y)=e & \delta_i(y)\le\delta_i(x),\\
 \delta_i(D(x,y))=\delta_i(x)&\delta_i(x)<\delta_i(y).
 \end{cases}                                                        \tag{1}
$$
For raw-tree algebras closed under products, (1) holds whenever all rows have $L_y^m(y)=e$. Indeed left multiplication fixes lower first moves, and the ordinal action is monotone. The assertion about lower first moves does not require fixation of the labels themselves.

Let $B$ be a subalgebra of $\prod_i A_i$ containing $e$, and let $\pi:B\twoheadrightarrow Q$ be a surjective homomorphism preserving $e$. Suppose $Q$ is finite, with a nonempty linearly ordered chain of ordinary levels below the level of $e$, and
$$
           D(x,y)=e\quad\Longleftrightarrow\quad
                          \delta_Q(y)\le\delta_Q(x).                    \tag{2}
$$
For $m=3$ this holds automatically in every F table. The top is occupied only by $e$, since $D(x,e)=x$.

**Finite lifting lemma.** For every finite list of elements of $B$ there is one coordinate $i$ at which all comparisons between their ordinary images in $Q$ agree exactly with the corresponding factor comparisons. Elements of the list with ordinary images have ordinary coordinate levels. Elements with image $e$ have coordinate levels above all those ordinary coordinate levels, although their coordinate labels need not be $e$ or even have equal levels.

No restriction is imposed on the size of the product. The lemma does not claim that $\pi$ factors through one coordinate as a homomorphism.

## 2. Proof

Choose $h\in B$ projecting to a label at the greatest ordinary level of $Q$. Include it in the list. Form the term
$$
                   G(x,y)=D(h,D(h,D(x,y))).
$$
Consider first a coordinate where $h$ is ordinary, suppressing subscripts. If $\delta(x)<\delta(y)$ and $\delta(x)\le\delta(h)$, the inner $D(x,y)$ has level $\delta(x)$ by (1). Thus $D(h,D(x,y))=e$ and $G(x,y)=h$. In every other case the inner result has level above $\delta(h)$, so the middle result has level $\delta(h)$ and $G(x,y)=e$. In particular the only two possible results are literally $h$ and $e$. Where $h=e$ the result is always $e$.

In $Q$ the term $G(x,y)$ is $h$ exactly when $\delta_Q(x)<\delta_Q(y)$, using the same letters for images. Indeed by (2) the inner result is then ordinary, so its level is at most that of $h$. The other case has inner result $e$, middle result $h$ and outer result $e$. This uses no assumption of lower-label fixation in $Q$.

On the two results $h,e$, interpreted as true and false, negation of $g$ is $D(h,g)$ and conjunction of $g,g'$ is $D(g,D(h,g'))$. These tables follow directly from $D(h,h)=e$, $D(h,e)=h$ and $D(e,y)=e$. Evaluate the following finite conjunction in $B$.

1. For each listed $x$ with ordinary image require $G(x,e)$.
2. For each strict comparison $\delta_Q(\pi x)<\delta_Q(\pi y)$ in the list require $G(x,y)$.
3. For each pair with equal ordinary images in level require the negations of $G(x,y)$ and $G(y,x)$.

The conjunction projects to $\pi h\ne e$, so has a coordinate unequal to $e$. At that coordinate $h$ is ordinary and every requirement is true. The first group bounds all the relevant coordinate levels by $\delta_i(h)$. Consequently the second and third groups give all the required strict comparisons and equalities. This proves the lemma.

## 3. Application to F

Suppose $Q$ witnesses $F(N)$ and the factors have level actions with $\delta_i(x*y)=x(\delta_i(y))$. Suppose every row $x$ in each factor has the following property. At each ordinary input $w\ge\delta_i(x)$ with ordinary output, the level ordinals admit an elementary
$$
 E_w:V_{w+\omega}\longrightarrow V_{x(w)+\omega}
$$
with critical point $\delta_i(x)$ and the indicated action through $w$ on all realized levels. This holds in the algebras of [the product theorem §3](products.md) by that theorem and the definition of first move. The ordinals naming levels can depend on the factor.

Choose a lift $b_y\in B$ of each $y\in Q$. Include in the finite list all $b_y$ and every product $b_x*b_y$. Apply §2. The function
$$
                \delta_Q(y)\longmapsto \delta_i((b_y)_i)
$$
is now well defined and strictly increasing on all ordinary levels. Whenever $x*y$ is ordinary in $Q$, the coordinate product $(b_x)_i*(b_y)_i$ has exactly the level of $(b_{x*y})_i$. Thus **every ordinary evaluation in the whole table** agrees in this single coordinate. In particular the level identification and the maps for the lifts of the interval rows prove $F_{\rm loc}(N)$ as defined in [the local comparison](local-maps.md). Unwanted coordinate levels need not be removed, since only the levels of $Q$ appear in this requirement.

Hence [the rank obstruction](local-maps.md) applies even after taking subalgebras of products and homomorphic images, under hypothesis (1). The proof covers direct products with arbitrarily many factors and allows a different lift for every table element. The case $m=3$ is enough for standard generators with three-step saturation.
