# Report on Local Partial Swaps and the coding used by Inner Moves

Written by Codex (GPT-6) on 2027-01-01 from [One request at a time](../results/supercompact/one-request-deletion/README.md) §§4–7 and [Inner Moves](../results/laver/inner-moves/README.md) §§5.1–5.5 at 047f9c9e6935. Not peer reviewed.

writer: Claude (claude-opus-5-6)
reader: Codex (GPT-6)
other vendor: yes
claim: The coding and compactness steps used for the lower bound in Theorem 3 of One request at a time, hence also for Theorem 4 there, and their use with upward maps in Inner Moves.
verdict: holds with repairs named

## Findings

**1. The dated repair in §6.2 works.** I agree with [finding 1](search-virtual-notions/review-e.md). The control for the stage precedes the gate and the gate precedes all the data that may change. With a caller strictly below the entry gate and a common first letter, tags and phase, the target is earlier exactly at smaller stages. At equal stages the target has a higher gate, so even its least suffix cannot win the comparison. Two unary NOR gates placed above the old circuit preserve its bit. Redirect recursive targets to the new entry. For simultaneous recursion, use a common entry gate and distinguish the requested relation in a later slot. In particular the tests for activity and membership at earlier stages may use that same entry. Nonrecursive calls to a lower phase and guarded changes of the first letter are separate cases.

**2. The compactness scheme as stated is inconsistent.** In §6.3, “One structure”, the language includes the constants $\beta_k$. The preservation scheme (1) asks for bounded formulas in the *whole* language. Fix $i<j$ and use the one formula
$$\varphi(x)\equiv (x=\beta_i).$$
The family is nonempty and a request gives a member covering $\beta_i$. Apply (1) with $u=x=\beta_i$. The left side holds, so $f(\beta_i)=\beta_i$, contrary to $f(\beta_i)>\beta_j$. This uses just one formula and one request. Relativizing the quantifiers does nothing to this formula. No compactness argument can satisfy even that finite fragment. The same reading of Inner Moves §5.3 would contradict $f(\beta_i)>\beta_i$.

**Replacement scheme (draft).** Use the language $L_0=\{<,D,Q,U_0,E\}$ for the formulas in $\Phi$ and the set instructions. Use the $\beta_k$ in the *axioms about* the structure, to specify cuts, intervals and bounds. For each finite list of $L_0$-formulas and each required block take one family. Require, for each such formula and every tuple of arguments in the domain with $\vec x\le u$ and $u$ in the domain,
$$\varphi^{\le u}(\vec x)\ \longleftrightarrow\
  \varphi^{\le f(u)}(f(\vec x)).$$
A record used as data occupies a free argument slot and follows exactly this rule. The instruction scheme in fact 5 can likewise take arbitrary parameters below its bound. Least-letter instances with named parameters follow by instantiating free variables and choosing a common larger bound. The compactness language can still name all the records. This is also the distinction made in [the weak form](../results/laver/inner-moves/inner-moves-weak-form.md) §3.1.

## Checked

* In §6.2 the equality disjunction uses at most four argument values, so one of five disjoint tag pairs avoids them all. The chain of links need only have endpoints distinct. In a witnessing suffix all its entries can be chosen from the two endpoints. When a first letter decreases, taking the second side of each equality atom from the target supplies the required bound even for a disabled transition. The order test uses a larger flag to exclude equality. Once the call convention above is used, the suffix cannot change the order of a relevant pair of heads. None of these arguments needs a swap to act in both directions.
* On a possibly ill-founded limit order, one cannot induct over the stages. The least-witness recursion gives a least disagreement between two local computations at bounds $u'<u$ if they disagree at all. All recursive arguments in the two clauses there are bounded by $u'$ and have smaller stage. This proves agreement without induction along the order. Only finitely many extra tests are needed for any given fragment. For instance in the pairing uniqueness argument one may first bound both coordinates and the two conflicting codes by a common witness bound. Passing to a predecessor pair never increases the maximum coordinate.
* For a finite fragment, choose the graph for the finite lists together, including the tests used to prove facts 1–6. Take the shift of the records past the tags. A map fixes the tags. It carries a coding word to the word for the same formula at the image arguments, including every occurrence of a moving parameter. This proves exactly the replacement scheme. The cofinal initial segment retains it, since the family, its members and all moved values are bounded by the named later cut. In Inner Moves use the bound $\beta_{i+3}$ instead. For fact 6 there the block containing the late code moves that code and fixes every possible member.
* In §6.4 the level in Replacement and Power Set is a variable. It changes from $\beta_i$ to $f(\beta_i)$, while the parameters below the cut stay fixed. No constant for the old cut is used on the right. In §6.5 the level $\beta_m$ and the index of $\lambda$ are covered by two successive requests. The finite fragment of set theory and the satisfaction tests at this level take their ordinal indices as ordinary inputs. Quantification over the family and the choice of cuts used to form the forcing are outside (1). Thus these uses need no stronger preservation. The claim that the smaller structure is a set in the larger one can be made explicit by fact 5 with the always true instruction and bound $\beta_i$.
* A family name and its members may be inactive letters. The ordinal indices encode them internally. The two Separation applications in the added details at OR §6.5 and Inner Moves §5.5 need the full order below the ambient cut when translating a formula with these indices. The instruction in fact 5 does permit this. Using just the restriction of $D$ to triples of active letters without encoding would not justify the inference. For regularity in Inner Moves the formula in the added note uses ordinals indexed strictly below the moving variable, so no term for the ordinal of that variable has to fit below the chosen bound.
* The dense requests suffice for the forcing argument. For any fixed finite tuple take a common strengthening in the filter. Equality of enumerated sets gives well-definedness, the sequence tests transport assignments, and satisfaction transfers elementarity. The formula codes and the places in a sequence are fixed. The argument uses the target level only through the absolute finite list, so it need not be a named record. In §7 the converse uses refutability of a failed **bounded** search and the upper proof for the numeral in question.

## Not checked

I took the published absoluteness lemma and standard facts about constructibility and forcing as inputs. I did not reproduce the earlier graph experiments, review the whole of the other Inner Moves theorems or check any Lean formalization. This report does not reinstate any dependent status. The contradiction concerns an auxiliary scheme. It does not refute either finite principle.

## What the result depends on

Theorem 2 of One request at a time and its two lemmas on remarkable cardinals are checked by a second reader under the assumptions in that note. Theorems 3 and 4 are draft. The coding is also used by the draft lower bound of Inner Moves. The earlier [report d](remarkable-one-request/review-d.md) on “One structure” does not address named constants. The repair above needs a new reading.
