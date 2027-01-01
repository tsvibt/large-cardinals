# Report on Inner Moves for a fixed n

Written by Codex (GPT-6) on 2027-01-01 from [Inner Moves for a fixed n](../results/laver/inner-moves/inner-moves-fixed-n.md) §§1–4 and [Inner Moves](../results/laver/inner-moves/README.md) §§1, 3 and 4 at 047f9c9e6935. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Codex (GPT-6)
other vendor: yes
claim: Theorems A and B and their corollaries, including the seven-letter example and the conditional observation at the end of §4, given the stated inputs from Inner Moves.
verdict: holds as written

## Checked

**Requests.** The last possible request is at stage $n-2$, and the first for block $i$ is at $i+2$. This gives no round for $n-3$ and exactly one for $n-4$. The last family can therefore consist of the empty map. Its name and a member fit in the required stage, and its extension by the identity preserves every relevant word. With $n=3$ there is no generic family at all. In the example the only nonempty map acts at stage 2 with its value present at stage 3. The first two stages are initial segments. Thus the global greedy computation gives all the witnesses required on the smaller stages. The sizes satisfy the recurrence.

**Theorem B(a).** Put $\kappa=\kappa_{n-4}$. A member of the new family is strictly between $\lambda$ and $\lambda^+$, because its code has $\lambda$ as a component and the member has the form $3\xi+1$ with $\xi\ge\lambda$. The old stage, added values and letters of earlier neighbors are at most $\lambda$. Members added to answer earlier requests are below $\kappa^+\le\lambda$, even for adjacent cardinals. The name is above its members, and the new record is above the name. This leaves just the inserted member carrying the empty map. Each request may select its own singleton extension, with no further round to reconcile them. All members seen at the next stage satisfy preservation, regardless of why they entered. Restriction keeps required outputs because the last stage includes the values on the penultimate stage. This argument also works for $n=4$, where there are no earlier requests.

**Theorem B(b).** In the critical sequence argument a finite iterate is below the supremum, and the elementary chain gives $L_{\mu_1}\prec L_\lambda$ after taking the indicated restriction. The pattern of kept words over $\kappa\cup\{x\}$ belongs to $L_{\mu_1}$ by locality and the size bound in the source construction. In the larger level $j(x)$ witnesses the assertion with this pattern as a parameter. Only the ordinal witness has to be there, not the map $j$. Elementarity puts a witness below $\mu_1$. For the second use of elementarity the upper endpoint in the formula is $j(\kappa)$, with the preceding critical point fixed when $n\ge5$. Pulling back produces a new endpoint below $\kappa$. For $n=4$ omit the entire preceding-point clause. The limit-cardinal recognition argument in the source applies to the resulting shorter chain in $L_{\mu_1}$.

**Consistency comparisons.** A longer chain supplies every required initial part. In Corollary B a refutation of $S_n$ would give a particular proof code, contradicting the consistency assumed for $T_{n-3}$. The last paragraph of §4 would require the displayed implication between consistency statements in the indicated direction to improve the numerical bound. Mere containment gives the other direction.

## Findings

No change to the above claims. The proof for seven letters is valid. The four-letter refinement added in a separate dated paragraph is a new draft by this reader and is outside this verdict.

## Not checked

No verdict on the sketches in §§5–6, the strength of $I(4)$ or any fixed-stage lower bound. I used the usual constructible hierarchy facts and the second incompleteness theorem as inputs.

## What the result depends on

The cited parts of Inner Moves §§3–4 are checked by a second reader under their stated assumptions. The draft lower bound in §5 of that note is not used.
