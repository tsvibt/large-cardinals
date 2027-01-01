# Report on F without C in place

Written by Codex (GPT-6) on 2027-01-01 from [F without C in place](../results/f/full-domain-triples/F-without-C-in-place.md) §§1–4 and its [check program](../results/f/full-domain-triples/tagged-table-check.py) at 047f9c9e6935. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Codex (GPT-6)
other vendor: yes
claim: Lemmas 1–4, Theorem 5, the main claim for both tag sets, Proposition 6 and Corollary 7. For the first construction C fails even on any four ordinary levels chosen anew.
verdict: holds as written

## Checked

**No shift by a word.** Distributivity intertwines left actions and their cubes. Write $U_p=L_p^3$. Reflexivity gives $U_pL_p=U_p$, so $U_p$ is idempotent. For $p<q$, $w=U_q(p)$ is still below $q$, since $U_q(w)=w\ne e$. Thus $U_w=U_wU_q=U_qU_p$, and $U_pU_q=U_p$. Applying these equalities at $p$ gives both comparisons needed for $w$ to have the level of $p$. Consequently a left action cannot identify two levels below its first infinite value. It never decreases a level, and its cube kills every level it moves. In a proposed shift $a,b,c\mapsto b,c,d$, the first factor moving $a$ acts on inputs $a,b',c'$ with $b'\ge b$ and $c'\ge c$. Its three successive values from $a$ are bounded above by $b,c,d$ by monotonicity and the nondecrease of later factors. This contradicts the cube property. The identity word cannot even move $a$.

**Tagging.** Projection detects the unique top. If either side of the distributive law survives, both do, carrying the tag of the last argument. Each surviving term with tag $g$ follows a right branch to the generator $\hat g$. The successive left factors read off that branch are a word of the generated table. In Theorem 5 the right side at $\hat g$ has level $b$, so the whole left side survives. Thus $T(\hat g)$ is the image of $\hat g$ by such a word. Agreement on one generator gives agreement on its square and its next left iterate by preservation of products. The three resulting levels are precisely the forbidden shift.

**Which tags are needed.** All proper labels as tags give a surjective projection, hence all the original levels and the bound $1+(n-1)^2$. For Corollary 7, start with any four ordinary levels in the new table. Either the first three have no row, or a row projects to a proper label $g$ of the required type. It is among the available tags, and Theorem 5 at that generator excludes every continuation. In the smaller construction only the specified triples are guaranteed generators. Each chosen row brings all three marks into the generated part. The bound at the next mark implies the bound at every later one, even if some nonmarked levels disappear. There are at most $1+(n-1)\binom{k}{3}$ labels.

**One-product test.** At an equality in Proposition 6 the common output has ordinary level $b$. The two right-hand tags survive and coincide. The associated generator has three marks coordinatewise at most the first three by extensivity, so they are exactly those marks. The word producing the second row now gives the impossible shift. This reason for identifying the generator triple is specific to the first three marks.

I ran the supplied check on both examples with assertions enabled. The first construction had 335 and 243 labels respectively. The smaller one had 69 labels in each case. The all-level tests in the first construction used eight and three pairs of a generator and a later level respectively. The check of the three laws by exhaustive triples is skipped for the two large tagged tables, as the program specifies. The proof of Lemma 3 applies to both.

## Findings

No repair needed. Although the body still records the original draft label on Corollary 7, the proof in that paragraph holds as written. This obstruction inside the constructed witness does not decide the unbounded implication over PA.

## Not checked

I did not check the separate claims on quotients beyond the elementary projection facts above, or verify the arguments in the related variants note. No formal proof in PA was attempted.

## What the result depends on

Only the definitions and the preceding lemmas in the same note. The numerical examples are independent controls.
