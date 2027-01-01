> **Provenance.** Imported 2026-12-31. Source: branch cardinals/busy-beaver-pi01, commit 548f066538cc, path jobs/2026-12-27-busy-beaver-pi01/README.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: open. Changes at import: 4 links remapped, working instructions restated as open next steps. Not peer reviewed.

# Finding strong $\Pi^0_1$ statements in finite principles

**Deferred research direction · 27 December 2026**

This direction is best resumed once there are several more finite principles with credible lower bounds, or when a proof turns up a particularly simple forbidden configuration. The [project criteria](../../../method/criteria.md) apply, and the current literature should be checked first. Others are already pursuing Laver tables and small proof-search machines. The opportunity for this project is to find a short universal law in **another finite operation** and explain why it has strength.

**First open step.** Take the two most promising lower-bound proofs. For each, mark the first place where the proof needs an arbitrarily large witness. Ask whether a contradiction in the target theory would instead force a *specific finite violation* of some law about the operation. If so, write down what the violation looks like before trying to implement a machine.

## Why the quantifier change matters

A typical principle here says $\forall k\,\exists w\,R(k,w)$ with a finite check $R$. Its search halts on every input if the principle is true. Fixing $k$ gives a single halting question, but every actual halt has a finite verification in PA. The shortest proof might still be enormous. Running the searches in sequence and signaling each success puts the original question into **infinite beeping**, a $\Pi^0_2$ property.

For ordinary Busy Beaver, look for a true law $P=\forall x\,D(x)$ with a primitive recursive test $D$. A blank-tape machine can halt on the first failure. For a recursively axiomatized target $T$ such as ZFC, a useful sufficient package is

1. Prove $P$ from an appropriate stronger hypothesis. State the assumptions supporting its truth.
2. Prove $\mathrm{PA}\vdash P\to\mathrm{Con}(T)$, or give another reason $T$ cannot prove $P$. With the displayed implication, Gödel's second theorem applies if $T$ is consistent.
3. Prove in a base available to $T$ that the literal machine runs forever iff $P$. Count binary working states on an initially blank two-way tape, excluding the halt state.

Then $T$ cannot prove **any standard numerical upper bound** $BB(s)\le B$ at that machine's size $s$. It could combine such a bound with the finite trace through step $B$ to prove nonhalting. Arithmetic $\Sigma^0_1$ soundness also rules out proving a false halt.

**Aim at consistency.** Trying to recover the original uniform reflection theorem can be impossible. If a true $\Pi^0_1$ law $P$ implied $\Sigma^0_1$ reflection for PA over PA, then $\mathrm{PA}+P$ would prove its own consistency. Any contradiction would give a PA proof of $\neg P$, and reflection would give $\neg P$. This also rules out recovering LT this way by [Hu's theorem](https://github.com/Rogerhu12/laver-reflection). It leaves the strength of individual universal consequences wide open.

## Where to look

- **Compare two events within a finite bound.** Write $E_A(k,s)$ for “some witness of kind $A$ of size at most $s$ succeeds at level $k$,” and similarly for $B$. Ask whether $\forall k,s\,[E_A(k,s)\Rightarrow E_B(k,s)]$. A failure is finite even if one search never terminates. Saying that the two least sizes *exist* and are ordered adds back a totality requirement. Check for a trivial inclusion of witness classes, and for vacuity in a nonstandard model where neither event occurs.
- **Find an obstruction inside one object.** Look for two paths that cannot cross, a first deletion that cannot happen too early, or a configuration that cannot recur after a specified operation. Test the law on arbitrary admissible objects, including ones far from the large-cardinal construction.
- **Inspect the proof of the lower bound.** Specialize a soundness argument to a contradiction. Can the finite operation itself generate the comparison needed for a refutation of arbitrary length? A proof that still asks for a large witness at each length has left the original existential quantifier in place. Keep proof codes and model construction in the metamathematics. Reject any proposed finite rule that amounts to checking proofs or supplying fragments of a model.

Here are possible starting points. None is a conjectured lower bound.

| Starting point | What to inspect | First check |
|---|---|---|
| [Delayed deletion][dd] | Compare the first losses along two orders of copying and filtering on a complete board. | Test all allowed replies. A board need not admit globally coherent choices. |
| [Full-domain triples][f] | Compare where two rows first cross a marked level, especially on the last unmarked input below it. | Check whether monotonicity alone proves the comparison. Remove the full-domain condition and seek a counterexample. |
| [Replay windows][rw] | Look for incompatible finite patterns of inspection times forced by replaying a shared prefix. | Separate actual replay from fresh play and test whether feedback is essential. Count the cost of checking strategies. |

For each survivor, record the exact law, a small example, the distinctive interaction, the closest prior work, the best elementary proof attempt and the first missing implication over PA. Test for an upper proof strictly below LT. A universal law can be much weaker than its parent. Start optimizing state counts only once the law itself looks interesting.

## Existing benchmark and code

[Dmitriy Volynkin's question](https://mathoverflow.net/q/519793) asks about $p_n(1)\le p_n(2)$ at every level of the classical Laver tables. The row periods are powers of two. A failure is exactly a column where row 2 is zero and row 1 is nonzero. At width 8 the two periods are both 4.

The [66-state construction and literal table](laver_pair.md) implement this search, adapting [an existing period-32 evaluator][q5]. The [generator and tests](laver_pair.py) run with Python 3.10 or later.

~~~sh
python3 laver_pair.py --test
python3 laver_pair.py
~~~

The paper argument covers arbitrary widths. The bounded tests check the implementation, including the four possible outcomes of a row test. The argument has not been formalized. **There is no independence result for this machine here.** A proof of the inequality in ZFC would close off this route. Check the status of the question before spending time on it.

### Comparison points as of 27 December 2026

| States | What the construction addresses |
|---:|---|
| 26 | [Goucher's beeper][beep] signals infinitely often iff $\mathrm{ZFC}+\mathrm{WA}_0$ is $\Sigma^0_1$ sound. |
| 27 | [Fixed period 32][q5] gives a halting-time lower bound conditional on reaching that period. See also the [proof-length results][length]. |
| 162 | [LT162][lt162] uses a proof search for a consistency statement involving $I\Sigma_1+\mathrm{LT}$. Its authors describe the verification limits. |
| 145 / 143 | The [ordinary ZF/ZFC comparison][wiki] lists [145 states][zf] under consistency of ZF and [143][nf] under the stronger assumption of consistency of NF with Cantorian Sets. Recheck the record and assumptions before claiming an improvement. |

**Decision — defer.** Keep the Laver example as a benchmark. Resume with a comparison or obstruction supplied by a new finite principle. A good outcome would be an independently interesting universal law even if a smaller machine has appeared by then.

[dd]: ../../delayed-deletion/laver-reversal-attempts/DD-research-handoff.md
[f]: ../../f/full-domain-triples/README.md
[rw]: ../../rw/replay-windows/replay-windows.md
[beep]: https://github.com/apgoucher/wa0_beeper
[q5]: https://github.com/hzyhhzy/laver-table-results/blob/e293216d0d51591e1c216c9f0b91136f2c52d212/busy-beaver/q5-27/README.md
[length]: https://github.com/hzyhhzy/laver-table-results/tree/e293216d0d51591e1c216c9f0b91136f2c52d212/two-superhuge
[lt162]: https://github.com/wlad-svennik/notes/tree/main/lt-bb162
[zf]: https://github.com/wlad-svennik/notes/tree/main/fusion/machines/ZF145
[nf]: https://github.com/wlad-svennik/notes/tree/main/nf-fiber-bb143
[wiki]: https://wiki.bbchallenge.org/wiki/Logical_independence
