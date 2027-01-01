> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-fixed-huge-candidates/digits.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# The two-step mask question has an elementary construction

[Question A of the main note](README.md) asks for arbitrarily many marks, with a trajectory through each triple. The following is a draft solution. Its point is to separate the role of consistent multiplication from the mere existence of replies. It leaves the left-distributive question open. In particular, it does not address DD itself, where one mask must survive arbitrarily many passes.

We use the convention that a mask at width $N$ is an increasing finite list of elements of $[0,N)$, returning $N$ from the end of the list onward. Composition always includes the marker. Write $d(a)$ for its first move, defaulting to $N$.

**Claim.** Given a board satisfying A on $n$ positions, there is one on $N=2^n$ positions whose marks are 0 and the powers of 2 with marked exponents. Moreover we may preserve the extra condition that a proper mask has no visible input strictly beyond its first image $a(d(a))$. Start with the identity and the cuts on two positions, marking both.

**Thus the minimum width for $k$ marks in A is exactly $b_k$ from §4 of the main note.** Clip each new board just after its largest mark. Clipping to $s$ replaces every value $\ge s$ by $s$ and restricts inputs to $[0,s]$. This commutes with composition because all maps are extensive. It replaces $d$ by $\min(d,s)$, so the two reply equations survive. The largest mark is replaced at each step by two raised to its power, giving widths $2,3,5,17,65537,\ldots$. The red-triple argument gives the matching lower bound.

The [checker](digits.py) constructs these boards directly in the clipped widths through 17. At width 17 it gets 458 generators and 751 masks after closure. All 564,001 pairs have replies. In fact we compared the resulting set with the independent search in [check.py](check.py) and obtained the same masks.

## The masks

Put $m(u)=v_2(u)$, the number of trailing zero bits, and $m(0)=n$. Take the identity, all initial cuts, and every single move (fix points below $z$, send $z$ to a chosen $y$ with $z<y<N$, then saturate). Add two types of generators. They fix everything below a base $u<N$, act as
$$
u+x\longmapsto u+F(x)\qquad(0\le x\le r)
$$
and saturate after $u+r$. The very last visible output may be increased arbitrarily, staying below $N$. We require $r<2^{m(u)}$, $F(x)<2^{m(u)}$ for $x<r$ and $F(r)\le 2^{m(u)}$ before any increase. Every displayed output must actually be visible.

- **Translation.** $F(x)=2^i+x$, with $i<m(u)$ and $0\le r\le 2^i$.
- **Digit substitution.** For an old mask $g$, put $p=d(g)$ and $h=g(p)<m(u)$. Replace each set bit at position $t$ by one at $g(t)$, adding the resulting powers of 2. All used digits must be defined, with $2^p\le r\le 2^h$.

These are increasing since a highest differing bit dominates all lower bits. They first move $u$ or $u+2^p$, respectively. In both cases the last visible input is at most the first image, so the third step from the first move is invisible.

Take the closure under composition. The first move of a composite is the smaller first move. Its visible inputs form a subset of the visible inputs of each factor and its values dominate both factors pointwise. Thus the extra condition and hence the cap persist.

Every new triple containing zero has the form $0,2^i,2^j$ with $i<j$. Translate by $2^i$ up to $2^i$ and increase the last output to $2^j$. For a triple of positive marks, use the corresponding old witness on the digits at base zero, keeping inputs through the middle mark. These choices obey all bounds.

## Replies

It suffices to find a reply to each ordered pair of generators $a,b$. For fixed $a$, composing the replies to two right factors gives a reply to their composite. To copy through a composite left factor, copy successively through its factors in order of application. Both statements follow by substitution in $ca=ab$, $d(c)=a(d(b))$, using the minimum rule for composition.

Write $z=d(b)$. If $a(b(z))=N$, take the cut at $a(z)$. If $a(b(z))<N$ but $a(b(z+1))=N$, use the single move $a(z)\mapsto a(b(z))$. The equations are immediate since earlier inputs are fixed by $b$. Hence assume two moved pairs are visible. This excludes a cut or single move on the right. An identity on the left simply returns $b$. A cut on the left can truncate $b$ by composition with that cut. A single move on the left is handled by the next paragraph with base its last input.

Let $u$ be the base of $a$. If $z<u$, then $b(u)$ is invisible or at least $u+2^{m(u)}$. Indeed a translation starting at $v<u$ and still defined at $u$ adds at least $2^{m(u)}$, since $0<u-v\le 2^i$ and $2^{i+1}$ divides $v$. For digit substitution at $v$, the leading bit of $u-v$ is moved and has position at least $m(u)$, since $0<u-v<2^{m(v)}$. All lower bits move weakly to the right. Hence $ab$ saturates from $u$ onward. For a single move on the left, saturation of $ab$ follows immediately from $b(u)>u$. The composite $ab$ itself is a reply since $a$ fixes earlier inputs and $d(ab)=z$.

The two visible moved pairs now exclude a single move on the left. It remains that $z\ge u$. The base $v$ of $b$ lies in $[u,u+r]$. Indeed if $v<u$, the only possibility is $z=v+2^p$. For $v<u<z$ one has $u+2^{m(u)}\le z$, too far. At $z=u$ the first image of $b$ is at least $u+2^{m(u)}$, again too far.

Let $w=a(v)$ and let $T$ be the last input with $a(b(T))<N$. Thus $z<T$, and $T<b(T)\le u+r$. Our reply will fix points below $w$ and use the following generator at $w$, keeping inputs through $a(T)$ and increasing its last output to $a(b(T))$ if needed.

1. If $a$ translates, use the same rule as $b$. The base $w$ has the same trailing zero count as $v$ if $v>u$. If $v=u$, it has $i$ trailing zeros where $a$ translates by $2^i$. In that case the first image of $b$ lies strictly below $u+2^i$, so its shift exponent or first new digit is $<i$. Only the last output can reach or exceed the block boundary.
2. If $a$ substitutes digits by $g$ and $b$ translates by $2^i$, translate by $2^{g(i)}$.
3. If $a$ substitutes by $g$ and $b$ substitutes by $k$, use any old reply $l$ with $lg=gk$ and $d(l)=g(d(k))$.

Here are the details for 2 and 3. Write $G$ for the bit substitution by $g$, and $m=m(v)$. For $x<2^m$ in range, before endpoint enlargement,
$$
a(v+x)=w+G(x).
$$
Indeed $v-u$ has its low $m$ bits zero. For $v>u$ we have $m(w)=g(m)$, since $m<m(u)$. For $v=u$ we have $m(w)=m(u)$. At $x=2^m$ only an inequality $a(v+x)\ge w+2^{g(m)}$ is needed when this point is in range. This follows by carrying bits using $2\cdot 2^{g(t)}\le 2^{g(t+1)}$. The boundary case cannot arise if $v=u$.

For translation the offset $x$ is below $2^i$ before its possible final input $2^i$. Thus $G(2^i+x)=2^{g(i)}+G(x)$ there. At equality carrying only increases the result. For substitution, the identity $lg=gk$ on digits gives the required equality at every forced pair before the last. The identity for first moves gives precisely the desired first moved offset. At the last pair use the same calculation before any enlargement, then monotonicity and the boundary inequality. Thus the prescribed final output is at least the natural one.

In both cases the first image offset is a power of two strictly below the block size at $w$, since $b(z)<b(T)$ and the first image lies strictly inside the old block. The input offset at $a(T)$ is no larger than this first image offset, since $T\le b(z)$. For case 3, let $s$ be the highest bit of $T-v$. Then $k(s)$ occurs in the original final offset of $b$ before enlargement. If $k(s)<m$, that offset added to $v$ is at most $b(T)$ and alignment shows that $g(k(s))$ is defined. If $k(s)=m$, we already have $v>u$ and $g(m)$ is defined from $v-u$. Thus $l(g(s))=g(k(s))$ is visible, and $l$ is defined on all smaller digits as well. For $v>u$ the resulting digit is at most $m(w)$, with equality only for the lone bit at the boundary. For $v=u$ the natural output at $T$ is bounded by that of $a$ on $b(T)$ before enlargement of $a$, also at most the block boundary. In case 2, the bound follows directly from $g(i)<m(w)$ and the cap on the input offset. Hence natural outputs stay in the block, allowing equality at the boundary only on the last one. These checks allow the entire generator, including the intervening inputs skipped by $a$.

This gives $c(a(t))=a(b(t))$ up to $T$. Later pairs saturate on both sides by the chosen cutoff. The first move is $a(z)$, completing the construction.
