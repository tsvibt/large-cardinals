> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-columns-and-reflection, commit 8a0b2425228a, path jobs/2026-12-27-f-columns-and-reflection/F-C-separation.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: checked by a second reader (Claude, claude-opus-5-6, two reports), assuming the coding templates in F-lower-bound-audit.md (“L3 continued”), which is a draft. It also uses sections 1 to 6 of F-internal-C.md, sections 1 to 3 of F-linear-columns.md and the table laws in section 1 of F-two-copies-Mahlo.md, which were read as parts of this argument. The separation assumes that PA + C is consistent. Changes at import: 3 links remapped. Not peer reviewed.
>
> Report: [reviews/2026-12-31-claude-f-one-column-separation-summary.md](../../../reviews/2026-12-31-claude-f-one-column-separation-summary.md).

# A direct separation of F from the one-column principle

27 December 2026 · Arithmetic proof for review · [Project criteria](../../../method/criteria.md)

**Claim over PA.** With $C_r$ as in [the finite construction §1](F-internal-C.md), I get
$$
          \forall r\ \bigl(C_{r+4}\ \Longrightarrow\
                          R(\mathrm{PA}+C_{\bar r})\bigr).          \tag{1}
$$
Here $R$ is uniform $\Sigma^0_1$ arithmetic reflection and the bar indicates an inserted numeral in a theory code. Consequently
$$
             F\ \Longrightarrow\ R(\mathrm{PA}+C).
$$
If $\mathrm{PA}+C$ is consistent then it cannot prove F. The analogous statement holds for each fixed $C_r$ with its own consistency assumption. Together with the finite reductions this makes a strict hierarchy at spacing four, under the corresponding consistencies.

This is a paper argument. It needs [the finite construction §§1–6](F-internal-C.md) and the elementary table laws in [L §1][L]. It gives a short version of the numerical part of [Hu §§5,8][Hu] directly below. It avoids all label domains above the numbers, all graph comparisons, and all forcing. The larger set-theoretic bound in the companion note still uses those arguments.

## 1. The exact finite input

Fix $r$ and assume $C_{r+4}$. Use the columns, base $B$, support $D$, and retained data of [§2](F-internal-C.md). In this argument we can omit every pair and cell. Use the first $n-2$ moves only to grow a chain from $U$ by prepending, then act by the last two moves as in §2. This provides arbitrarily high and long chains
$$
                 B\to O\to T^0\to\cdots\to T^\ell
$$
with the retained data. We need the following properties.

1. We may advance the present column $T^0$ along the chain, or apply any simultaneous action fixing through $B_h$ and keeping the last coordinate ordinary. Retain the earlier data as specified in §2. The actions fixing through $B_h$ form a monoid. Visibility of the last coordinate is checked separately at each application. Position witnesses between present columns belong to it.
2. At $X$ the numbers admitted are $0,\ldots,D(X_0)$. This initial segment can only increase under simultaneous action or advancement. One edge from an available full column increases the upper bound by at least one by (5) of §2.
3. If $n\le D(X_0)$ then **in this very table** there is a chain of $n$ edges of height $h-1$ starting at $X^-$. Use the copy by a position-$h$ witness for $B\to X$. The original $B,h,D$ are unchanged throughout this shorter chain.
4. For $p\ge1$, if $3p+5\le D(T^0_0)$ and two more edges are present, there is a code for $C_r(p)$ at most $g(r,p,D(T^2_0))$, for one primitive recursive $g$. This is the finite claim of §§3–6.

The test calculus below uses only these facts and the definition of an edge.

## 2. Numerical tests alone

Use rank-zero atoms for numerical equality, order, zero, successor, and the graphs of addition and multiplication, evaluated on actual assigned numbers. Allow also atoms for bounded arithmetic truth, with the formula code part of the syntax. The only test constructor is
$$
                      [\vec z\,;\,A_1,\ldots,A_m],
$$
of rank $k=1+\max_i\operatorname{rank}(A_i)$ for a nonempty list. It expresses the denial of simultaneous witnesses. The tuple can be empty. Write $KA=[\,;A]$. This suffices for arbitrary first-order formulas, since it gives negation, negated conjunction and negated existence.

At a prefix $X_0,\ldots,X_k$ evaluate the command as follows. There must be **no** permitted action $J$ with $JX_k$ ordinary and tuple $\vec z$ from $0,\ldots,D(JX_0)$ making every $A_i$ true at its required prefix of $JX$. Permitted means fixing through $B_h$. Numerical parameters retain their values. This definition makes sense on arbitrary increasing ordinary prefixes above $B_h$. It does not require a full column at the image.

Three facts will be used.

* Tests persist under permitted action when their rank stays visible. For commands use composition of the actions. For atoms use numerical invariance.
* Enlarging the last coordinate of a command preserves it by monotonicity of visibility. The children use smaller ranks. At rank zero the atom is unchanged when the parameters are still admitted.
* Tests pass over an edge $X\to Y$ of height at least their rank, with $B_h<X_0$. For rank $k>0$ the position-$k$ witness $Q$ maps the first $k$ coordinates to the corresponding ones and $QX_k<QY_{k-1}\le Y_k$. Use the preceding two facts. At rank zero the assertion follows directly.

## 3. Deciding commands

A condition is a finite list of numerical names with tests required on them and static numerical predicates of the types specified below. It is open if for all height and length bounds there is a full chain as in §1 of at least those dimensions with values assigned from the initial segment at $T^0$ satisfying the requirements there. Include enough height for the listed tests. The empty condition is open.

**Decision lemma.** For a command on existing names, one can either add the command or add fresh names for its bound tuple and all its premises, preserving openness.

Suppose adding the command fails at some bounds $h_{*},\ell_{*}$. To get an extension by its premises of length at least $m$ and any desired height, take an old realization of sufficiently large height and at least $m+1+\ell_{*}$ edges. By advancement the old requirements hold at $T^{m+1}$. The command must fail there. Let $J$ and a numerical tuple witness this failure, so $J T^{m+1}_k$ is ordinary. Let $Q$ be a position-$k$ witness for the composite edge $T^0\to T^{m+1}$. Then
$$
 Q T^0_i=T^{m+1}_i\quad(i<k),\qquad
 Q T^m_h<Q T^{m+1}_{k-1}\le T^{m+1}_k .
$$
Hence $JQ$ transports the **full first $m$ edges**, including all earlier retained data. The initial prefix through $k-1$ agrees exactly with the failure prefix, including the support time. The tuple is admitted there and satisfies the premises. Old tests persist under $JQ$. This proves openness for the second choice. It would be unsafe to assume that $J$ itself sees the full failing column.

Use a fair arithmetical enumeration of requests, repeating each request after its names exist. Decide all commands. In particular decide $KA$ for every test $A$ on names, which either selects $KA$ or adds $A$. Introduce zero and successor names using §1(2), advancing once if necessary. Include a named sequence $0,\ldots,r$ at the outset by advancing $r$ steps. Require its actual numerical values in each realization.

For each pair of names $p,q$ add a name $x$ subject to the static requirement
$$
  p=0\ \lor\ q\ne 3p+5\ \lor\
   \exists u\le g(r,p,x)\ \operatorname{Cert}(r,p,u),              \tag{2}
$$
where the last test checks a witness of $C_r(p)$. This is just a primitive recursive predicate on numerical values. Take a realization longer by two edges. In the first two cases choose zero. Otherwise use §1(4) and choose $x=D(T^2_0)$. Advance two edges. This proves openness in all cases. Conditions need only keep (2), which is unchanged under subsequent actions, and never have to recompute a maximum. Scheduling pairs avoids assuming numerical totality in the eventual structure.

Choose the least allowed open extension at each step. Call a test selected if it occurs at some step. Every internally finite list of selected requirements has a common realization of arbitrary height and length. A command is selected exactly when there is no tuple of names with all its premises selected. One direction follows in a common realization by testing at identity. For the other use its decision request. Thus the selected tests satisfy the ordinary truth clauses. Numerical equality is a congruence by common realizations for the atoms and induction on tests for the commands. Take the quotient of names by selected equality. Nothing here assigns a single external numerical value to each name throughout all realizations.

## 4. Induction

Let $A(i)$ be a test with named parameters. Write $k=1+\operatorname{rank}(A)$. If induction fails we have selected tests
$$
 A(0),\qquad KA(n),\qquad
             [i,j\,;\,\operatorname{Succ}(i,j),A(i),KA(j)] .       \tag{3}
$$
Take a common realization of height $h\ge k+2$, including the zero assignment. Let $N$ be the actual number assigned to $n$ there. Use §1(3) to obtain $N$ edges at height $h-1$ starting at $(T^0)^-$. All of (3) still holds on that initial prefix. The first and third tests pass along the entire shorter chain. Every number $0,\ldots,N$ is present throughout.

Suppose $X\to Y$ is one of those edges and $KA(i+1)$ holds at $X$. Then $KA(i)$ holds at the modified prefix
$$
                      X_0,\ldots,X_{k-1},X_{k+1}.
$$
Indeed if $JX_{k+1}$ is ordinary, $KA(i+1)$ persists at the ordinary image prefix through position $k$, and the successor pair is still admitted. An instance of $A(i)$ there would contradict the third test of (3) at $X$ using this very $J$. This proves the enlarged rejection. A position-$k$ witness $Q$ maps its first $k$ coordinates to those of $Y$ and satisfies $QX_{k+1}<QY_{k-1}\le Y_k$. Thus $KA(i)$ holds at $Y$ at its usual rank. After $N$ steps $KA(0)$ contradicts $A(0)$ at identity, including the case $N=0$.

This descent uses the numbers in one finite realization. There is no requirement that $N$ be below $h$, or that the selected names include names for the intermediate values in that particular realization.

## 5. Arithmetic and proof codes

For a numerical atom on names, either the atom or its rejection is selected. In the latter case it is false in any common realization including that rejection, by identity. Thus any finite list of atomic answers can be read in a common realization. Successor exists by the requests, is injective and never hits zero. Existence of predecessors for nonzero numbers follows by induction. The graph of addition at $a,0$ has value $a$. If it has value $c$ at $a,b$, the named successors of $b,c$ give the next graph fact by a common realization. Induction gives totality. The same argument using addition gives total multiplication. Uniqueness, the recursion equations and order follow from the numerical atoms, or one can define order in PA and identify it with the atom by induction. In detail, for fixed $a$ both orders are false at $b=0$, and at $b+1$ each is equivalent to its value at $b$ or $a=b$. Hence the selected arithmetic satisfies PA. Standard term formulas are interpreted using these functional graphs.

For each bounded formula $\eta$ let $B_\eta$ be the corresponding rank-zero atom of actual bounded truth. It agrees with the interpreted formula by induction on syntax. For terms include their finite graph computations in the common realization. Boolean steps use the atomic answers there. For a bounded existential name the value $w$ of the bound. A named witness gives the positive bounded answer by a common realization. If no name witnesses the smaller bounded atom below $w$, the command denying such a tuple is selected. In a common realization containing that command, the graph of the bound and a purported positive bounded answer, the actual witness below $w$ is present by the initial segment property. It contradicts the command at identity. This proves agreement.

Given a positive named $p$, take a name $q$ for $3p+5$ and use the corresponding $x$ from (2). If the arithmetic rejected the bounded search in (2), name its rejecting computation. A fixed bounded verification of the computation, the numeral graphs through $r$, the calculation of $q$, positivity of $p$ and (2) hold together in an actual realization, an impossibility. The decider is primitive recursive and PA proves its correctness, so acceptance gives an internal certificate. This proves $C_{\bar r}$ for the selected arithmetic.

For the uniform formalization, use codes with decreasing subformula codes and finite lists of assignments. Testing a command in a given realization recursively examines only a finite monoid and finite numerical tuples. Bounded truth is evaluated by finite trees. PA proves totality of these evaluations by induction on codes. Openness is a fixed arithmetic predicate quantifying over bounds and finite realizations. Least open extension needs classical arithmetic, with no assumption of a computable test for openness. PA proves by induction that every finite initial history exists uniquely. For any internally finite list of selected tests, collect the witnessing stages and take their maximum by PA induction.

Existence of a stage selecting the translation of a formula on names therefore gives a single arithmetic satisfaction predicate for this quotient. The command decisions and substitution induction give its truth clauses for supplied codes, including induction matrices by §4. No truth predicate for the arithmetic doing the selection is used beyond bounded evaluation. Induct on the lines of any supplied $\mathrm{PA}+C_{\bar r}$ proof. If its end formula says a program halts, a selected computation witness and its bounded verification, together with the numeral data, give an actual halting computation in a common realization. This proves (1). This last coding convention is the numerical specialization of [the earlier audit][audit].

Finally, F gives $C_4$ by the marked construction, and $C_0$ implies C by deletion. Proof substitution gives $R(\mathrm{PA}+C)$, hence $\operatorname{Con}(\mathrm{PA}+C)$. Gödel's second incompleteness theorem gives the claimed separation under consistency. Replacing $0,4$ by $r,r+4$ gives the hierarchy. The stronger set-theoretic application is separate.

[L]: ../full-domain-triples/drafts/F-two-copies-Mahlo.md
[audit]: ../full-domain-triples/reports/F-lower-bound-audit.md
[Hu]: https://hexagonmath.org/pdf/2612.03816v1
