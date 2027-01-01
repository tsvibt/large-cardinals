> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-words-and-cuts, commit a210d2dc52dc, path jobs/2026-12-30-f-words-and-cuts/README.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft, except for one claim. The equivalence of the question on words with F over PA, with a loss of one mark each way (sections 1 to 4 of the proof), is checked by a second reader (two reports, both by Claude, claude-opus-5-6). It uses sections 1.1 to 1.3 of ../partial-functions/README.md, which both readers also read and found correct. Changes at import: 4 links remapped; opening sentence restated; remark on how the checker was run cut; one heading renamed. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md](../../../reviews/2026-12-31-claude-f-other-equivalent-forms-summary.md), for that claim only.

# F as a question about lengths of words

30 December 2026 · Paper proofs over PA · [Quantifier experiments](Quantifiers.md) · [Terms and prefix trees](Terms.md) · [Reproducible checks](check.js)

Here F is the [Full-Domain Triples](../full-domain-triples/README.md#the-finite-question) principle, the finite question this project studies in connection with huge cardinals. The project has a [paper upper bound from 2-hugeness](../full-domain-triples/reports/F-upper-bound-audit.md). The reductions here transfer the bounds of F. They do not settle its exact strength.

## The question

Take a list of $N$ words $w_0,\ldots,w_{N-1}$ over $\{0,\ldots,N-1\}$, each of length at most $N$. Positions start at zero. Regard a word as the partial function from positions to letters. Put $D(i)=w_i(i)$.

Require
$$
w_i\circ w_j=w_{w_i(j)}\circ w_i,\qquad D^3=\varnothing .
$$
An undefined subscript denotes the identity. Equality of partial functions includes their domains. The second condition says three steps along the diagonal are never defined.

**Can we select rows with arbitrarily many distinct lengths so that**

1. Every letter of a shorter selected row is less than the length of every longer selected row.
2. For every three selected lengths $a<b<c$, some selected row of length $c$ sends $a\mapsto b\mapsto c$?

The two tests involve only selected rows. The laws apply to the whole list. A length may occur many times.

This is a $\Pi^0_2$ question. The answer sought is existence of a list and selection for every requested number of lengths. One can require exactly that many by discarding entire length classes. The proof below gives the equivalence with F. In fact asking for $k+1$ marks in F suffices for $k$ lengths, and $k+1$ lengths suffice for $k$ marks in F.

### Example

Here is the eight-row table of the [earlier partial-function note](../partial-functions/README.md), with a selection for the new question.

| Row | Word | Selected length |
|---|---|---|
| 0 | empty | 0 |
| 1 | 4444 | |
| 2 | 6666 | |
| 3 | 454566 | 6 |
| 4 | 0000 | 4 |
| 5 | 020266 | |
| 6 | 010144 | |
| 7 | 0123456 | |

Row 3 sends $0\mapsto4\mapsto6$. Its own index is 3. The diagonal runs $3\mapsto5\mapsto6$ and stops. The list's row 7 cannot just be added to the selection, since that would demand three more trajectories.

## What changed

In the earlier deterministic partial-function formulation every mark $a$ needed its own special row of domain $a$ and range in $a$. The witness for $a<b<c<d$ needed an index strictly between $a$ and $b$. The new statement drops both requirements and uses one global law on the diagonal. There is no supplied ordering of algebra elements by level, no specified mark positions, no prescribed row index and no fourth length in the trajectory test. There is still a restriction relating different lengths. Dropping it is not part of the proof.

The key step is that **three iterations of any row give a single row**, allowing the identity as an extra row. Thus the domain of that iterate is an initial segment even though a composite of arbitrary words can have holes. The three-block argument about arbitrary compositions in [Quantifiers](Quantifiers.md) led to this local criterion. The interval argument there led to selecting whole classes of rows by length.

## Proof

Use juxtaposition for multiplication. Fill missing entries with $e=N$, adjoin the row $ey=y$ and put $xe=e$. Write $L_x(y)=xy$ and $U_x=L_x^3$. Composition is rightmost first. The first word law is exactly
$$
x(yz)=(xy)(xz).
$$
This follows by filling the two partial composites. When $xy=e$ the missing subscript gives the identity. In particular left translations and their compositions are endomorphisms fixing $e$. Write $s(x)=xx$ on this enlarged table. Since $L_x$ is an endomorphism, $s^j(x)=L_x^j(x)$ by induction. Thus $D^3=\varnothing$ means $U_x x=e$ for all labels.

Recall that an F-table has the displayed multiplication laws and the total preorder
$$
x\preceq y\quad\Longleftrightarrow\quad U_x y=e.
$$
Write $\delta x$ for its level, $\infty=\delta e$. A triple witness for $A<B<C$ has $x,xx,x(xx)$ at those levels. For each later marked $D$ one needs such a witness sending all levels below $C$ below $D$. This applies to unmarked inputs too.

### 1. The root calculation

Call $r$ a root when $rr=e$. Then $L_r^2=L_r$. If $r$ is a root and $r(yy)=e$, **$L_r L_y$ is a root row**. Put $t=ry$. We have $tt=e$ and $L_rL_y=L_tL_r$. If $t=e$ this is $L_r$. Otherwise $rt=t$, hence $t<r$ in the numerical order since row $r$ is undefined at $r$ and defined at $t$. This also holds if $r=e$. Then $tr=e$, since $tt=e$ and row $t$ has initial domain. Thus $L_t L_r=L_t$.

For any $x$ with $U_x x=e$, put $u=xx$ and $v=xu=uu$. Then $vv=x(uu)=e$, and
$$
U_x=L_v L_u L_x .
$$
Indeed $L_x^2=L_u L_x$ and $L_x L_u=L_v L_x$. The lemma first makes $L_v L_u$ a root row $L_p$, since $v(uu)=vv=e$. Now $pu=v(uu)=e$ by evaluating at $u$. So the lemma applied to $p,x$ makes $U_x$ a root row. This works separately for each such $x$.

Consequently $U_x$ has initial domain and kills $x$, so $x\le y$ numerically implies $x\preceq y$. This gives totality. Transitivity holds because $U_xy=e$ gives $U_xU_y=L_{U_xy}^3U_x=U_x$. The only top label is $e$ since $U_e$ is the identity. We have recovered an F-table.

### 2. Strictness up to the top

Every endomorphism $H$ fixing $e$ preserves comparisons by $HU_y=U_{Hy}H$. Each $U_y$ is idempotent since $U_yL_y=L_{U_yy}U_y=U_y$. For $x\prec y$, put $v=U_yx\ne e$. Since $U_yv=v$, we have $v\prec y$. Thus $U_vU_y=U_v$ and $U_xU_y=U_x$, giving $U_vx=U_xv=e$. Hence $v$ ties $x$. If $Hx\ne e$, then $U_{Hy}Hx=Hv\ne e$ since $Hv$ ties $Hx$. This proves strict increase until the top. In particular a translation $g$ acting on a finite chain is extensive, and $L_x$ fixes every level strictly below $\delta x$ since its cube does so.

### 3. From selected lengths to F

Every selected length $c$ is an exact level boundary. Its row is defined on all smaller positions and on no larger or equal ones. No tie can cross that cut since translations preserve ties and $e$ is alone at the top. Thus for every label $z$,
$$
z<c\quad\Longleftrightarrow\quad\delta z<\delta c .
$$
This includes $c=N$, in which case $\delta c=\infty$. Discard the largest selected length, leaving ordinary, distinct levels.

Take a selected row $i$ for three retained lengths $a<b<c$. Then $U_i a=e$ by the two transitions and the length. Thus $\delta i\le\delta a$. If the inequality were strict, applying $L_i^2$ would give $\delta(i(ii))<\delta c$ by §2, since $L_i^2a=c$ is ordinary. Then row $i$ would be defined at $i(ii)$, contrary to $U_i i=e$. Hence $i$ ties $a$ and its orbit has the three required levels. For any later retained $d$, every letter in that row is below $d$ by condition 1. The boundary equivalence at $c,d$ gives the full-domain rule.

### 4. From F to selected lengths

Use the [canonical-root quotient and numbering, §§1.1–1.3](../partial-functions/README.md#1-from-f-to-the-list). In that construction tied roots are identified by a congruence preserving levels, with the top class still a singleton. Each level has a unique root. Number ordinary labels by level, placing the root first within each. The first index at a level counts all labels below it. Erase $e$ from the outputs. Rows are words by monotonicity and satisfy the composition law. The quotient is still an F-table, so the diagonal law holds.

Keep the first $k$ marks, writing their root indices as lengths. Select the root row at each such index. It has that exact length and takes values below it by the cut calculation of §2. For each triple select the witness given by the next original mark above its third member, using the extra mark if necessary. Its action on roots sends $a$ to $b$ to $c$, because endomorphisms send roots to roots. It kills $c$ and everything higher. Full domain gives length exactly $c$ and all entries below the next mark. All selected rows therefore obey both tests.

## Checks and next question

Run `node check.js` without dependencies. The script checks the eight-word example, the root lemma on all valid lists of sizes three and four, and the prefix recursion in [Terms](Terms.md). These are selected finite checks. The new reductions are paper arguments, without Lean verification. The forward direction uses the repository's canonical-root construction. The most useful next question is whether the completely unrestricted diagonal can be allowed **while keeping the same two transitions**. The last section of [Quantifiers](Quantifiers.md) explains one variant that removes the diagonal law by changing a transition.
