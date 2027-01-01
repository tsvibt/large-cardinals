> **Provenance.** Imported 2026-12-31. Source: branch cardinals/rank-exact-cover, commit 7c345ed10832, path jobs/2026-12-30-rank-exact-cover/shared-combinatorics.md in the project's private working repository. Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# Shared offers and the high coordinate of the owner

30 December 2026 · Paper proof for a restriction of [Team Prices](team-prices.md)

I can lower Shared to the **Private upper bound** while retaining all failure feedback, all the exact success data in the current test, and part of the success feedback. The restriction is on comparisons involving the first coordinate of an earlier chosen token's owner. It leaves the full problem open.

## A closure condition on the rule

Use the definitions in the Team Prices note. A successful record from a face $G$ displays $G$, its price, the player $z$ and its chosen token $((w,e),i)$. Thus $w<\max G$ is the first coordinate of the **owner**, which can differ from the player in Shared.

Take an accepted pattern and fix a height $l$ of some of its successful records. Allow the first coordinates $w>a$ of the owners of displayed success records of height $l$ to be increased weakly, simultaneously. All other fields stay put. Require the following comparisons to stay unchanged.

* Preserve the order with ties between the moved fields, including consistency of repeated records.
* Preserve their comparisons with the elements of the current face, with $0,a$, and with all fields of all displayed records of height at least $l$, except for the optional failure fields (threshold, index and player). Even the face and price of each such failure record remain protected.

Require that every resulting legal pattern is still accepted. This is a condition on a finite rule table. It is automatic for Private because the displayed player fixes $w$ there. Arbitrary comparisons within a successful record, among successes at the same height, and arbitrary tests on all failure data alone are permitted. One can also ignore the high part of $w$ entirely while using all the rest of each successful record.

**Proposition.** Under this condition Shared follows from one strongly compact cardinal. It suffices to have, for every positive integer $m$, some uncountable regular $\kappa$ with a fine $\kappa$-complete ultrafilter on $P_\kappa(\beth_m(\kappa))$. The lower bound via the plain Friedman fragment is unchanged.

## Infinite construction with auxiliary positions

Fix the order and take a long ordinal segment $I$ as in the original proof, with $a=\kappa$, all ordinal vertices active and all faces with at most $2n+1$ nonzero vertices. Choose one ultrapower $j:V\to M$ by the fine ultrafilter, covering $j''I$ by a set $Z$ of internal size below $j(\kappa)$. It has critical point $\kappa$. The usual proof by Erdős–Rado for marks requires only a finite number of beth steps, and the low normalization uses a normal measure at $\kappa$ obtained from this embedding.

In addition to the real ordinal points, allow temporary ordered positions only for the high first coordinate of a chosen successful owner. These positions are available as data in records, never as rows, players, ordinary candidate tokens, team members, indices, or vertices. At each height $h$ before assigning its own labels all lower records have been fixed, including these auxiliary positions. Offers use arbitrary **real** candidates and the actual ordered patterns of the lower records.

Use the usual price, the least $p<h$ such that every group of fewer than $\kappa$ players can be served internally in one row $s\le p$, default $h$. Fix the standard designated miss teams at each cheaper threshold, with indices assigned by the original rule. All these data are real.

For a face priced below $h$, take the image of the computation so far in $M$. Write $Z_h=Z\cap j(h)$ and use the following group there.

$$
 Y_h=\bigl(Z_h\setminus[\kappa,j(\kappa))\bigr)\times\min(\kappa,h).
$$

Here the second factor is the ordinal as a set. This group is internally of size less than $j(\kappa)$ and contains the images of all original players. Each of its members has a standard second coordinate. It is served internally by a single row of price at most $j(p)$ by the definition of $p$ and elementarity. Choose one such assignment for each such face. Keep the tokens of the images of original players. Their owner second coordinate and token index are below $\kappa$, so we can simply use them in the original construction. An owner first coordinate of the form $j(w)$ is used as the real point $w$. Otherwise its value $t$ in the target has $j(\kappa)<t<j(h)$. Set

$$
 \theta(t)=\min\{\xi\le h:t<j(\xi)\}.
$$

Use an auxiliary position immediately before $\theta(t)$, above every real below that ordinal. The cut is a limit of cofinality at least $\kappa$, since $j$ is continuous at smaller cofinalities. For equal cuts arising at this height order these positions by $t$ with ties. The same ultrapower is used across a height. Put new positions before previously created positions at the same cut. This gives an ordered extension in which the current labels are admissible for all future test patterns. In particular they compare with all real points just as $t$ compares with their images. All tables can be treated separately on the same real complex.

### Finite realization at a single height

For any finitely many of these successful assignments at height $h$ and any prescribed finite set of real parameters there are **actual** tokens with the same owner second coordinates and indices, preserving all comparisons of owner first coordinates among these assignments and with the parameters. Keep all original real owner coordinates fixed. Each auxiliary coordinate can be realized strictly between $a$ and its cut. For each face one real row at most its price serves all the selected assignments of that face. The offers hold using the earlier records with their auxiliary positions as originally constructed.

Indeed, package this finite demand as one existential assertion about the structure through the lower heights, using the named faces, prices, players, parameters and cut ordinals. In the image structure all requirements hold by the selected assignments on $Y_h$. In particular the possible first coordinates in the target are ordinals, and a strict upper bound on $t$ is $j(\theta(t))$. Elementarity gives the desired assertion downstairs. The same argument works for fewer than $\kappa$ demands and parameters, using sequences of length less than $\kappa$.

### Marks and extraction

Choose the marks exactly as in the original high thinning and low normalization. They use ordinary prices and small failure teams only. The ordered positions supply extra data for offers but do not add colors to the tables of prices or avoidance tests.

Take the original descending cut with the following prescription. At height $h$ all required success records there are known. They are the records already requested by a higher successful offer and the success records demanded by the final links at height $h$. No later cut step can enlarge a link there or request a new success record there. Apply the single-height realization simultaneously to these choices, using as real parameters all the finitely many real points so far named in the cut, including all data of previously selected positive patterns and the headers of retained faces down through height $h$. For each retained success face keep a common witnessing row and all lower records needed for its offers. They evaluate with auxiliary owner positions still in place at lower heights. An auxiliary position now requested at a lower height must be realized there with precisely the comparisons used in these patterns. This is possible because the request fixes comparisons with real parameters, and comparisons to other as-yet-unrealized owners are handled next.

For clarity, consider any one selected positive pattern involving successful records of several lower heights. When the greatest of those heights is processed, the replacements there must preserve comparisons to auxiliary positions at the smaller heights that occur in **this pattern**. Add their finitely many cut ordinals to the real parameter set. A position with the same cut at a smaller height was placed above the one now being replaced, so the strict upper bound by the common cut keeps this comparison. A smaller cut is strictly below a sufficiently high representative, as enforced by the added parameter. A larger cut stays above. On processing the next height, include the real representatives just chosen in the parameters. Inductively every selected positive pattern survives. Vertical descent and the extra activation of indices at the appropriate stages work exactly as in the original finite cut.

It remains to exclude new offers against a designated failure. For any purported new offer, take its actual list of finite lower records and restore the auxiliary positions in it in **increasing** order of their heights. Each step only raises certain first coordinates, and within that height the order with ties was preserved by simultaneous realization. Every comparison to the current face and to the real headers and successful fields at that height or higher is unchanged. Indeed those data were already known when these representatives were chosen. For records at strictly higher heights the owner fields are still real at this restoration step. Optional failure entries that may have been added later are precisely the data exempted from this comparison requirement. The closure condition on the rule therefore keeps the purported offer accepted at each step. In the end it is an offer in the original calculation to the original player using a token of a member of the original failure team. This contradicts the designated miss. A finite order containing only real points is now sufficient.

The proof uses no normality of the fine ultrafilter. It does use unrestricted comparison of positions in the image for the finite realization, and the stated closure assumption when restoring a negative test.

## Why the unrestricted problem remains

If a rule can require the displayed owner's high first coordinate to equal the current row, replacing an auxiliary position by a real point may make that row newly successful. Even requiring the coordinate to be strictly below the row creates a similar risk when the row lies between the representative and its cut. The finite descent has no advance list of all active lower rows. Realizing a token may itself require activating its representative, for example if its original supporting offer required the owner's first coordinate to equal the supporting row. This is a specific remaining obstruction to extending the proof to arbitrary Shared.
