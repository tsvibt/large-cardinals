# Shelah agreement: a finite statement in which a function sets how far a copy agrees

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01, under the direction of Tsvi Benson-Tilsen. Made from the repository pages linked below and the two web sources in section 9. Revised the same day by a second job of the same model after two readings. Section 11 lists the changes. Section 12 has the remarks of a third reader. Nothing here is peer reviewed.

Status, part by part:

- Theorem 1, the thinning lemma with the bounded form, the Lemma of section 5, Theorem 2 and Theorem 3a: **checked by a second reader**.
- Theorem 3b: **draft**, and only an outline. Every sentence that denies a proof of SA from Woodin cardinals rests on it.
- Theorem 3a for SA without clause 2(b), and a lower bound at a Shelah cardinal: **open**.

Report: [summary of three reports](../../../reviews/shelah-agreement/summary.md). Two readers read an earlier text and said "holds with repairs named". The third read the whole repaired text and says "holds as written" for every part except 3b ([report c](../../../reviews/shelah-agreement/review-c.md)). All readers are Claude (claude-opus-5-6), the same model as the writer. They do not count as independent.

Depends on: the definitions of [Shelah](../../../definitions/shelah.md) and [Woodin](../../../definitions/woodin.md) cardinals. No other result of this repository is used.

## 1. Results in short

**SA** ("Shelah agreement", section 3) is a statement about finite tables. In it a letter k is fixed first. Every function f on the letters below k that turns up later must be answered by a letter t. Everything up to t can then be copied below k, and f says where t goes: if the copy sends k to k̄, it sends t to f(k̄).

| claim | status |
|---|---|
| **Theorem 1.** ZFC with one Shelah cardinal proves SA. | checked by a second reader, proof in section 4 |
| SA is equivalent to a form with an explicit bound on the table, so it is Π⁰₁. | checked by a second reader, proof at the end of section 4 |
| **Lemma** of section 5: kept words record bounded formulas. | checked by a second reader |
| **Theorem 2.** If k may be chosen after f, one Woodin cardinal is enough (statement WA). | checked by a second reader, proof in section 6 |
| **Theorem 3a.** ZFC proves: SA implies Con(ZFC + a proper class of measurable cardinals). | checked by a second reader, proof in sections 7.1 to 7.5 |
| **Theorem 3b.** ZFC proves: SA implies Con(ZFC + a proper class of Woodin limits of Woodin cardinals). | draft, **outline** in section 7.6 |
| Theorem 3a for SA without clause 2(b). | open |
| SA gives back the consistency of a Shelah cardinal. | open |

**The statement has changed.** The first text of this note had no clause 2(b) in SA, and its rule 1 was false as worded. Two readers accepted the proofs of Theorems 1 and 2 for that text, once the words "with p ≼ k" are added to rule 1. One of them found that Theorem 3a was not proved for it. Clause 2(b) closes that gap. It costs nothing in Theorems 1 and 2.

**What this says about Woodin cardinals.** Suppose 3b is right and ZFC + "there is a Woodin limit of Woodin cardinals" is consistent. Then that theory does not prove SA. Otherwise it would prove its own consistency. The same holds for ZFC with one Woodin cardinal. The proof from a Woodin cardinal breaks at one named step: k is chosen before f.

**The warning.** The wording "a function is given in advance" points the wrong way. If the functions are given before the critical point, one Woodin cardinal does everything (section 6). Shelah strength needs the opposite order: first the point, then the function.

**Verdict.** SA is not proposed as a good principle. Its choice rule names every function that can be defined with bounded quantifiers. That is too close to a model of set theory in disguise, the fault that stopped [BM](../../../principles/bm.md). What is worth keeping is the copying rule, the order of its quantifiers, and a proof that works without a well-order of the universe.

## 2. Words used

A **table** is a finite set X of letters with

- a **level** in {0, 1, 2, …} for each letter. Write x ≺ y if the level of x is smaller, and x ≼ y if it is not larger. Different letters may have the same level;
- a **partial product** xy that never rises: if xy is defined, then xy ≼ x.

Fix d ≥ 2. A **word** is a d-tuple w = (w₁, …, w_d) of letters. For comparison only, put w_{d+1} = w_{d−1}w_d. This letter can be missing.

A **pattern** is a finite list of conditions on a pair (w, v) of words. Each has one of two forms:

- w_s = v_t, with s ≤ d+1 and t ≤ d;
- v_t ≺ w_s, with s, t ≤ d.

A condition on a missing letter fails. Let Π be a finite list of patterns. Write **w → v** if v₁ ≺ w₁, no letter of v has a higher level than all letters of w, and (w, v) meets every condition of some pattern in Π.

Let D be a set of words. Go through D by the level of the first letter. A word is **kept** if it has no arrow to a kept word of D. This is well defined, since arrows lower the first letter. A kept v with w → v is called a **reply** to w. In game terms, kept words are the positions in which the player to move loses.

*Example.* Let d = 2 and let Π be the single pattern [w₂ = v₁, w₂ = v₂]. Then (x, y) → (y, y) exactly when y ≺ x, and (y, y) has no arrow. So (x, y) is kept exactly when y ≺ x fails. Here "kept" simply records the order of levels. Section 5 shows that longer words record every first-order property with bounded quantifiers.

## 3. The statement SA

Fix a letter k. Call a letter **low** if it is ≺ k. Relative to a set X_n of letters, an **operator** is a letter p ≼ k such that px is defined and low for every low x ∈ X_n. It is **rising** if x ≼ px, and **falling** if px ≼ x, for every low x ∈ X_n. Two letters g, p **agree below b** if gx and px are defined and equal for every x ∈ X_n with x ≺ b.

> **SA.** For all d ≥ 2, every finite list Π of patterns and every n ≥ 1 there are a table X, a set D of words over X, sets X₀ ⊆ X₁ ⊆ … ⊆ X_n ⊆ X with X_n^d ⊆ D, and a letter k ∈ X₀, such that X₀ contains low letters of levels 0, 1, …, d−1 and the following hold.
>
> 1. **Closure.** For i < n, X_{i+1} contains a letter of higher level than all letters of X_i, all defined products of two letters of X_i, and the letters of some reply to each word in X_i^d that is not kept. If p ∈ X_i **with p ≼ k** fails to be an operator, or to be rising, or to be falling, then it already fails at some low letter x ∈ X_{i+1}.
> 2. **Choice.** For i < n−1, every b ∈ X_i and every u ∈ X_i^{d−2}, there is c ∈ X_{i+1} with c ≼ b such that for every x ∈ X_{n−1} with x ≺ b: cx is defined, cx ≺ b, and if (u, z, x) is kept for some z ∈ X_{n−1} with z ≺ b, then (u, cx, x) is kept.
>    * **2(b), the choice depends only on what is asked.** For every m with i < m < n−1 and all x, x′ ∈ X_m with x, x′ ≺ b: either cx = cx′, or some z ∈ X_{m+1} with z ≺ b has exactly one of the words (u, z, x), (u, z, x′) kept.
> 3. **Shelah rule.** For i < n and **every** rising operator f ∈ X_i there are t, a ∈ X_{i+1} with k ≼ t such that for every m with i < m < n:
>    * for every falling operator p ∈ X_m the product ap is defined, lies in X_{m+1}, and ap ≼ t;
>    * there is a map e from Y = {y ∈ X_m : y ≼ t} to the low letters of X_{m+1} that fixes every low letter, and
>      * **e(t) = f·e(k)**;
>      * w is kept if and only if e(w) is kept, for all words w over Y (e is applied letter by letter);
>      * e(ap) agrees with p below e(t), for every falling operator p ∈ X_m with ap ∈ X_m.

**How to read "fails at x" in the first rule.** The letter p fails to be an operator at x if px is missing or not low. It fails to be rising at x if px is missing or x ≼ px is false, and falling likewise. The words "with p ≼ k" are needed. By rule 2 there are letters c above k with cx defined and low for every low x in X_{n−1}. Such a c is not an operator, and no low letter shows it.

**How to read clause 2(b).** A letter x asks a question: which z ≺ b make (u, z, x) kept? The letter c must give the same answer to two letters that ask the same question. Without this clause c may treat two names of one set differently, and then c is not a choice function on sets. Section 7.3 needs this.

**How to read the third rule.** The letter a is the copying map. It moves p to ap. The letter t stands for the moved function at k, in symbols (a·f)·k. The map e goes back down. It sends k to a low letter k̄, the height t to f(k̄), and each moved operator ap to p. The agreement with the original is in the word "kept": all words up to height t are judged by the same list, upstairs and downstairs.

**Order of the quantifiers.** ∀(d, Π, n) ∃(table, k) ∀f ∃(a, t) ∀m ∃e. The letter k comes before f. The letter t comes before the larger and larger sets that e has to handle.

**Example of one use of rule 3.** Take d = 2 and the pattern of section 2, so "kept" records the order of levels. Let the low letters include the numbers, with the number i on level i. Let fx = x+1, and let px = x for even x and px = 0 for odd x. Suppose X_m has the low letters 0, 1, 2, 3, and t is one level above k. Let u = ap be a letter of the level of t with ux = px for low x and uk = k. Then e fixes 0, 1, 2, 3 and can send k to 8, t to 9 = f(8), and u to a letter of level 9 that acts as p below 9. It could not send k to 2, because (k, 3) is not kept and (2, 3) is. It could not send k to 7 once the pattern list also tests the equation uk = k, because p7 = 0. So the rule asks for a k̄ that is large, that looks like k to every test, and for which f(k̄) looks like t. This illustrates rule 3 only. It is not a whole table for SA.

**Size.** Put s₀ = d+1 and s_{i+1} = (d+12)s_i^{d+1}. The **bounded form** of SA also asks that the table have at most s_{n+1} letters. As boxed, SA says "for every number there is a finite object" (Π⁰₂). The bounded form says "for every number, a finite check succeeds" (Π⁰₁), because levels can be renumbered below the number of letters. The thinning lemma at the end of section 4 shows that the two forms are equivalent.

## 4. Theorem 1: a Shelah cardinal proves SA

Let κ be a Shelah cardinal. It is measurable, so it is inaccessible.

**The big structure.** Give a set x the level ξ if its rank is in the interval [ωξ, ωξ+ω). So the sets of level < ξ are exactly the members of V_{ωξ}. Since κ = ω·κ, the sets of level < κ are the members of V_κ. Let the product ax be a(x) when a is a function with x in its domain, and missing otherwise. The rank of a(x) is below the rank of a, so products never rise. The letter k is κ. Low letters are the members of V_κ. Work in V_θ with θ = ωη, where η is a limit ordinal, large enough for the choices below.

**Kept words are local.** Define kept words on V_θ^d by recursion on the level of the first letter. An arrow w → v leads only to letters of level at most the highest level in w, and w_{d+1} also obeys this bound. So for every ξ the kept words over V_{ωξ} are computed inside V_{ωξ}, from membership alone. No well-order is used. Let K be the set of kept words and K₀ = K ∩ V_κ^d.

**Reading by Codex (GPT-6), 2027-01-01.** Locality here means agreement of the recursions on the smaller domain. It does not require the entire set of kept words over V_{ωξ} to be a member of V_{ωξ}. For example, with no patterns all words are kept and their ranks are unbounded there for ξ positive. For the Claim below, use induction in the ambient universe on the level of the first letter. Every possible target stays in the common domain, the arrows agree, and target levels are strictly smaller. Thus the two bits agree at the source.

**The embedding for f.** Let f ≼ κ be a rising operator in the true sense: f(x) ∈ V_κ and x ≼ f(x) for all x ∈ V_κ. Let f₀ be the restriction of f to V_κ. For α < κ let F(α) = ω·(level of f₀(α) + 1). Then F maps κ to κ. Since κ is Shelah, there is j: V → M with critical point κ and V_μ ⊆ M, where μ = j(F)(κ). Put t = j(f₀)(κ). By elementarity κ ≼ t and μ = ω·(level of t + 1), so

> V_μ = {y : y ≼ t}, and μ < j(κ).

So the moved function sets the height of agreement exactly.

Let τ be the level of t. Let a be the function that sends each falling operator p (true sense, level at most κ) to

> ap = j(p₀) restricted to V_{ωτ}, where p₀ is the restriction of p to V_κ.

By elementarity j(p₀) is falling on V^M_{j(κ)}. So ap is a subset of V_{ωτ}, because V_{ωτ} is closed under ordered pairs. Hence ap ≼ t.

*What is chosen.* An embedding j is a proper class, so we do not choose one for each f₀. In ZFC the definition of a Shelah cardinal is read with embeddings given by extenders, which are sets. For each f₀ the Claim below follows from the existence of one such j. The conclusion of the Claim speaks only of the sets f₀, t, a and κ. So for each f₀ we choose one pair (t, a) for which κ ≼ t, all ap ≼ t, and the conclusion of the Claim holds. There is only a set of functions f₀, so θ can be taken above all chosen a and t.

**Claim.** Let Y ⊆ V_μ and P be finite, where P consists of falling operators. Then there is e: Y ∪ {κ, t} → V_κ that fixes all members of V_κ, with e(t) = f(e(κ)), with w ∈ K iff e(w) ∈ K for all words over its domain, and such that e(ap)(x) = p(x) for all x ≺ e(t), whenever p ∈ P and ap ∈ Y.

*Proof.* We may assume κ, t ∈ Y. First, j(K₀) ∩ V_μ^d = K ∩ V_μ^d. By elementarity j(K₀) is the set of kept words over V^M_{j(κ)}, computed in M. Words over V_μ have arrows only to words over V_μ. Levels and function values of members of V_μ are the same in M and V, and V_μ^M = V_μ. So the two recursions agree on V_μ^d. In M look at the sentence: "there is a map e from Y to V_{j(κ)} that fixes the members of Y ∩ V_κ, satisfies e(t) = j(f₀)(e(κ)), satisfies e(w) ∈ j(K₀) iff w ∈ K for words over Y, and for which e(ap)(x) = j(p₀)(x) for all x ≺ e(t), whenever p ∈ P and ap ∈ Y." The identity on Y is such a map. Number the members of Y. Then the sentence mentions only finite tables, the fixed points y ∈ Y ∩ V_κ of j, and the values j(f₀), j(K₀), j(p₀), j(κ). By elementarity the same sentence with f₀, K₀, p₀, κ holds in V. ∎

**Building the finite table.** Let X₀ consist of κ and the ordinals ω·ξ for ξ < d. They have levels 0, …, d−1. Given X_i, add the following to get X_{i+1}.

- A set of higher level than all of X_i, and all defined products of two members of X_i.
- A reply, in the sense of V_θ, for each w ∈ X_i^d ∖ K.
- For each p ∈ X_i with p ≼ κ and each of the properties "operator", "rising", "falling" that p fails in the true sense, a member of V_κ at which it fails.
- For each b ∈ X_i, of level β, and each u ∈ X_i^{d−2}, if this pair was not treated before: a function c: V_{ωβ} → V_{ωβ} such that (u, c(x), x) ∈ K whenever some z ∈ V_{ωβ} has (u, z, x) ∈ K. Let c(x) depend only on the set Z_x = {z ∈ V_{ωβ} : (u, z, x) ∈ K}: take c(x) = G(Z_x) for one choice function G on the nonempty subsets of V_{ωβ}, and c(x) = ∅ if Z_x is empty. If β = 0, then c is empty. As a set of pairs c is a subset of V_{ωβ}, so c ≼ b.
- For each c added in this way at an earlier step for some b and u, and for all x, x′ ∈ X_i with x, x′ ≺ b and c(x) ≠ c(x′): a letter z that lies in exactly one of Z_x, Z_{x′}. There is one, because Z_x ≠ Z_{x′}.
- For each rising operator f ∈ X_i the two sets t and a chosen above.
- For each pair of a letter a added at an earlier step and a falling operator p ∈ X_i, the set ap.
- For each f treated at an earlier step, the values of a map e from the Claim with Y = {y ∈ X_i : y ≼ t} and P the set of falling operators in X_i.

Let X be X_n with all defined products of two members of X_n and one reply for each w ∈ X_n^d ∖ K. Let D be X_n^d together with these replies. In X a product counts as defined if its true value is in X. Renumber the levels that occur, keeping their order. Levels 0, …, d−1 keep their numbers.

**Kept words in D are the true ones.** The set K ∩ D has these two properties. A word in K has no arrow to a word in K. A word in D ∖ K has a reply in D, and the reply is in K. There is exactly one subset of D with both properties, by induction on the level of the first letter. Restricting products to X changes no arrow, because w_{d+1} is only compared with letters of v, which are in X.

**The rules hold.** If p ∈ X_i is an operator (or rising, or falling) relative to X_n, then p ≼ κ, and p is so in the true sense: otherwise X_{i+1} ⊆ X_n would contain a failure. This uses i < n. With this remark, rules 1 to 3 are what was added. In rule 2 the letter cx lies in X_n by closure under products, since c, x ∈ X_{n−1}. Clause 2(b) holds because the letter z was added. In rule 3, agreement below e(t) was proved for all x ≺ e(t), hence for those in X_n. Their products are in X.

**Count.** If X_i has at most s ≥ 1 letters, the old letters and the additions number at most s + 1 + s² + d·s^d + 3s + s^{d−1} + s^{d−1}·s² + 2s + s² + s² ≤ (d+11)s^d + s^{d+1} ≤ (d+12)s^{d+1}. The last step to X is covered too. So the bounded form of SA holds. ∎

**Thinning lemma.** *For all d, Π and n, if there is a table as in SA, then there is one with at most s_{n+1} letters.* The argument is elementary and uses no large cardinal.

*Proof.* Take X, D, X_0 ⊆ … ⊆ X_n and k as in SA. Let X′₀ consist of k and one low letter of X₀ of each level 0, …, d−1. Given X′_i ⊆ X_i with i < n, let X′_{i+1} be X′_i with the following letters. All of them exist in X_{i+1} by rules 1 to 3.

- One letter of higher level than all of X_i; all defined products of two letters of X′_i; the letters of one reply to each word over X′_i that is not kept.
- For each p ∈ X′_i with p ≼ k and each of the three properties that p lacks relative to X_n: one low letter of X_{i+1} at which it fails.
- If i < n−1: for each b ∈ X′_i and u over X′_i, if this pair was not treated before, one c as in rule 2. If i < n−1: for each c chosen at an earlier step for some b, u, and for all x, x′ ∈ X′_i below b with cx ≠ cx′, one z as in 2(b).
- For each rising operator f ∈ X′_i not treated before, one pair t, a as in rule 3. For each f treated at an earlier step, the values on {y ∈ X′_i : y ≼ t} of one map e as in rule 3 with m = i.

Let X′ be X′_n with all products of two of its letters that are defined in X, and with the letters of one reply in D for each word over X′_n that is not kept. Let D′ be the set of all words over X′_n together with these replies. In X′ a product counts as defined if its value in X lies in X′. Renumber the levels.

Arrows between words of D′ are the same in X and X′, because w_{d+1} is only compared with letters of v. As in the proof above, induction on the first letter shows that a word of D′ is kept in D′ if and only if it is kept in D. Next, let p ∈ X′_i with i < n and p ≼ k. If p lacks one of the three properties relative to X_n, then it fails at a letter of X′_{i+1} ⊆ X′_n. So p has the property relative to X′_n if and only if it has it relative to X_n. Hence rule 3 in X gives t, a and e for every f that is a rising operator relative to X′_n, and it covers every p that is a falling operator relative to X′_n. The products that the rules name are products of two letters of X′_n, and so they are in X′. The values ap with p ∈ X′_m lie in X′_{m+1}, because that set contains the products of X′_m. So rules 1 to 3 hold for X′. The count above applies. ∎

*Remark.* The bounded form is Π⁰₁ and equivalent to SA, and ZFC + "there is a Shelah cardinal" proves it. So already Con(ZFC + "there is a Shelah cardinal") implies SA. A false instance of the bounded form would be refuted by a finite computation, and ZFC would see it.

## 5. Kept words record bounded formulas

This lemma serves the lower bound. Let N be a set of letters with levels and a product. Suppose that a set of words over N is called kept so that, for w over N: w is kept if and only if w has no arrow to a kept word over N.

A **type list** is a list θ₀, …, θ_h of formulas in the variables r, x₁, …, x_l. Here θ₀ is "true", and each later θ_j is one of these:

- not (x_a = x_b); not (x_a ≺ x_b); not (x_{l−1}x_l = x_c);
- not (θ_i or θ_{i′}), with i, i′ < j;
- there is no z ≼ r with θ_i(x_a replaced by z), with i < j.

Every first-order formula in =, ≺ and the product with all quantifiers of the form "∃z ≼ r" occurs in such a list, up to equivalence, if all its variables are ≼ r. Other products x_a x_b = x_c are reached through two extra quantifiers: there are z, z′ with z = x_a, z′ = x_b, zz′ = x_c.

**Lemma.** For every type list there are d = h + l + 5 and a finite pattern list with this property. Let q₀, …, q_h ∈ N have strictly increasing levels, where q₀ has level 0. Let r, s, s′, x₁, …, x_l ∈ N and let all of q₀, …, q_h, s, s′, x₁, …, x_l be ≼ r. Then the word

> W_j(r, s, s′, x) = (q_j; q₀, …, q_h; r, s, s′; x₁, …, x_l)

is kept if and only if θ_j(r, x) holds in N.

*Proof.* Use names for positions: 1, tag₀, …, tag_h, r, s, s′, x₁, …, x_l. For j ≥ 1 every pattern "from j to i" contains the following conditions.

- w₁ = v_s and w_{tag j} = v_s. This forces w₁ = q_j, so the pattern applies only to words of type j.
- w_{tag i} = v₁. So v has type i.
- w = v at all tag positions, at r, and at all x-positions except one that may be freed.

The patterns are these.

- θ_j = not (x_a = x_b): one pattern to type 0 with w_{x_a} = v_{s′} and w_{x_b} = v_{s′}.
- θ_j = not (x_a ≺ x_b): one pattern to type 0 with w_{x_a} = v_{s′} and v_{s′} ≺ w_{x_b}.
- θ_j = not (x_{l−1}x_l = x_c): one pattern to type 0 with w_{d+1} = v_{s′} and w_{x_c} = v_{s′}.
- θ_j = not (θ_i or θ_{i′}): two patterns, to types i and i′, with no further condition.
- θ_j = no z ≼ r with θ_i: one pattern to type i with the position x_a of v free.

A word of type 0 has no arrow, so it is kept. Types go down, and so do the levels of their tags. So the demand v₁ ≺ w₁ holds by itself. The highest level in W_j(r, …) is that of r. So the free letter ranges exactly over the letters ≼ r, and the unused positions s, s′ of v can be filled with r. Now use induction on j. ∎

For the three atomic types the arrow copies letters of w. So those cases hold without the assumption that all letters are ≼ r.

**Machine test.** The script [check-kept-words.py](check-kept-words.py) builds the pattern list for one type list with h = 8, l = 4 (word length 17). On 12 random tables it compared "kept" with "true" for 2700 words: 1590 true, 1110 false, no disagreement, in 10.3 seconds. It tests the translation only, for that one list.

## 6. Theorem 2: with the other order, one Woodin cardinal is enough

**WA** is SA with these changes. X₀ contains a letter δ in place of k. Rule 3 is applied to every f ∈ X_i with f ≼ δ such that fx ≺ δ and x ≼ fx for all x ≺ δ in X_n. It must supply **k**, t, a ∈ X_{i+1} with k ≺ δ and fx ≺ k for all x ≺ k in X_n, and then it continues as before with this k. "Low", "operator", "rising" and "falling" refer to the k in question. In rule 1, the failures of p ∈ X_i are witnessed in X_{i+1} with respect to δ if p ≼ δ, and with respect to each such k ∈ X_i with p ≼ k. Rule 2 keeps its clause 2(b).

**Theorem 2.** ZFC with one Woodin cardinal proves WA.

*Proof.* Let δ be Woodin and let f: V_δ → V_δ satisfy x ≼ f(x). Apply the definition of Woodin to A = f. It gives κ < δ that is strong for A up to δ. We may take κ above any given bound below δ, by coding that bound into A.

First, f maps V_κ into V_κ. Suppose x ∈ V_κ and f(x) ∉ V_κ. Choose λ < δ with (x, f(x)) ∈ V_λ, and j with critical point κ, j(κ) > λ, V_λ ⊆ M and j(A) ∩ V_λ = A ∩ V_λ. Then (x, f(x)) ∈ j(A), so f(x) = j(f)(x) = j(f(x)). But the rank of f(x) is at least κ, so the rank of j(f(x)) is at least j(κ) > λ. This contradicts f(x) ∈ V_λ.

Next, let t = f(κ), let μ = ω·(level of t + 1), and choose λ < δ above μ and the rank of (κ, t). For the corresponding j we get V_μ ⊆ M and j(f₀)(κ) = j(f)(κ) = f(κ) = t, where f₀ is the restriction of f to V_κ. From here the construction of a, the Claim and the finite table are word for word those of section 4. ∎

**More functions change nothing.** Let (f_ξ), ξ < ν, be functions from V_δ to V_δ with ν < δ. Code them as one predicate A ⊆ V_δ. One κ works for all of them, and for each λ < δ one j does. So no finite statement in which the functions are listed before the critical point can need more than one Woodin cardinal through this kind of proof.

**The step that fails for SA.** In SA the letter k is in X₀. The operators f on the letters below k appear only later. Rule 2 with b = k makes them, and its words may mention k itself. Below a Woodin cardinal δ we get a κ that is good for functions named in advance. We do not get one κ < δ that is good for a function f_κ: V_κ → V_κ that depends on κ. In fact, suppose that for every assignment κ ↦ f_κ on the cardinals κ < δ some κ passes the Shelah test for its own f_κ. Then some κ < δ is a Shelah cardinal: otherwise assign to each κ a function for which the test fails. So this step of the proof cannot be had from a Woodin cardinal, or from a Woodin limit of Woodin cardinals, when no Shelah cardinal lies below it. Theorem 3b says more: no other proof from these hypotheses exists either, if they are consistent.

## 7. Theorem 3: what SA gives back

Work in ZFC and assume SA.

### 7.1 A limit structure

Fix a finite set Φ of bounded formulas, as large as the finitely many uses below require. Put all of them in one type list, and take the d and Π of the Lemma. For each n take a table as in SA. Form an ultraproduct of these tables by a nonprincipal ultrafilter on ω. Let N be the union of its X_i over the standard numbers i. Then N is closed under defined products. By rule 1 and the definition of D, N satisfies the hypothesis of the Lemma. A letter in N that is an operator (or rising, or falling) with respect to N is so with respect to X_n, by the last part of rule 1. Write D_b = {x ∈ N : x ≺ b}. Let q₀, …, q_h be low letters of levels 0, …, h. The following hold in N.

* **(C)** For all letters b, u⃗ and every φ in Φ there is c ≼ b that maps D_b to D_b, such that for x ≺ b: if φ(z, x, u⃗) holds for some z ≺ b, then φ(cx, x, u⃗) holds. Moreover cx = cx′ whenever x, x′ ≺ b and the same letters z ≺ b satisfy φ(z, x, u⃗) and φ(z, x′, u⃗). This last part is clause 2(b): if cx ≠ cx′, a witness z lies in N. The roof r of φ may be any letter above all letters involved. Such letters exist by rule 1.
* **(S)** For every rising operator f there are t ≽ k and a such that ap is defined and ap ≼ t for all falling operators p. For every finite set of letters ≼ t, k and t included, and every finite set of falling operators p, there is e that sends these letters to low letters, fixes the low ones, and has e(t) = f·e(k). It preserves all formulas in Φ with roof among these letters, in both directions. Each e(ap) agrees with p on **all** of D_{e(t)}.

For (S), first use the atomic types, which need no roof. If y is low, then y ≺ k, so y ≺ e(k). In particular the tags are ≼ e(r) for every roof r in use, and the Lemma applies to the image words.

### 7.2 First consequences

**No highest low level.** The identity on D_k is a rising operator by (C). So for each low y there is a low letter e(k) ≻ y.

**Codes.** If y₀, …, y_g ≺ b and q₀, …, q_g ≺ b, then some c ≼ b has cq_i = y_i. Call c a code of (y₀, …, y_g). Products never rise, so entries of a code are ≼ the code. Low tuples have low codes.

**Towers.** Let g ≥ 3. By (C) there is an operator f such that for every low x, fx is a code of (x, r̄₁, …, r̄_g) with x ≺ r̄₁ ≺ … ≺ r̄_g. It is rising. Any bounded property χ(x, r̄₁) that can be met by low letters r̄₁ can be demanded as well. Take t, a from (S). The statement "t is a code of (k, r₁, …, r_g) with k ≺ r₁ ≺ … ≺ r_g" has roof t and holds for the images of k and t under e. So it holds for k and t. Fix these r₁, …, r_g.

**Transfer.** Let φ be a bounded formula with roof t about k, t, low letters y⃗, letters ap, and other letters ≼ t. In it let each ap be applied only to arguments ≺ t. If φ is true, it is true with k, t, ap replaced by k̄ = e(k), f·k̄ and p, and with e applied to the other letters. This is (S).

**Values at low letters.** If p is a falling operator and x is low, then (ap)x = px. Take e with px and x among its letters. Since x ≺ e(t), e(ap)x = px. This reflects back.

**Any operator as a falling one.** For an operator p let p̂ be a falling operator with this action on low w. If w is a code whose first two entries are y, r with y ≺ r, then p̂w = py if py ≺ r, and p̂w = r if not. Otherwise p̂w = q₀. It exists by (C).

**Regularity.** *If p is an operator and b is low, then some low letter is above all px with x ≺ b.* Proof. Let x ≺ b and let w ≺ t be a code of (x, r₁). Take e with w, x, px, r₁ among its letters. Then e(w) is a code of (x, e(r₁)). Since px is low, px ≺ e(k) ≺ e(r₁). So e(ap̂)e(w) = p̂e(w) = px, and therefore (ap̂)w = px ≺ k. Hence "for all x ≺ b and all codes w ≺ t of (x, r₁), (ap̂)w ≺ k" is true. By Transfer, with k̄ = e(k) and r̄₁ = e(r₁): for all x ≺ b and all codes w ≺ fk̄ of (x, r̄₁), p̂w ≺ k̄. Such codes exist below fk̄, because g ≥ 3. The value p̂w is px or r̄₁, and r̄₁ ≻ k̄. So px ≺ k̄. ∎

### 7.3 A well-order of each D_b

The tables promise only *some* witness in each case. So nothing says that every definable set of levels in N has a least member, and the levels cannot serve as ranks. Well-orders have to be built inside.

**Subsets.** In the rest of section 7 let b have level at least 2. For a letter s ≼ b write [s] = {x ≺ b : sx = x}. If A ⊆ D_b is definable by a formula in Φ, then A = [s] for some s ≼ b: by (C) take sx = x for x ∈ A, and for x ∉ A take sx = q₀ if x ≠ q₀ and sx = q₁ if x = q₀. Call s a **set code** of A. One set can have many set codes. "Coded" means: has a set code.

**Relations.** Let R be a definable relation on D_b and b′ ≻ b. By (C) at b′ there is g ≼ b′ such that gx is a set code ≼ b of {y : y R x}, for every x ≺ b. So R is coded by g. The letter g is taken at b′ and not at b, because the values gx may have the level of b.

**Choice on sets.** Let b′ ≻ b. Use (C) at b′ with the formula "z ≺ b and not sz = z" about z and s. It gives c ≼ b′ such that cs ∈ D_b ∖ [s] for every s ≼ b with [s] ≠ D_b. By clause 2(b), cs = cs′ whenever [s] = [s′]. So G([s]) = cs is a function on the coded proper subsets of D_b, with G(A) ∈ D_b ∖ A.

**Well-order lemma.** *There is a coded linear order of D_b in which every nonempty coded subset of D_b has a least element.*

*Proof.* This is Zermelo's proof. Everything in it is definable by fixed bounded formulas in b, b′ and c, because a family of coded subsets of D_b is given by a set of letters s ≼ b, that is, by a coded subset of D_{b′}. We put these formulas into Φ. For a proper coded subset A put A⁺ = A ∪ {G(A)}.

Call a coded family of coded subsets of D_b *closed* if it contains A⁺ for each proper A in it, and the union of each of its coded subfamilies. The empty union gives ∅. The family of all coded subsets is closed. Let 𝒯 be the intersection of all closed coded families. It is definable, hence coded, and it is closed.

*𝒯 is a chain.* Call C ∈ 𝒯 a *cut* if T ⊆ C or C ⊆ T for every T ∈ 𝒯. Let C ≠ D_b be a cut. The family of all T ∈ 𝒯 with T ⊆ C or C⁺ ⊆ T is closed. For unions this is clear. For the step to T⁺ there are three cases. If C⁺ ⊆ T or T = C, it is clear. If T ⊊ C, then T⁺ ⊆ C or C ⊆ T⁺, since C is a cut. In the second case T ⊊ C ⊆ T⁺, and T⁺ has one element more than T, so C = T⁺. So this family is all of 𝒯, and C⁺ is a cut. A union of cuts is a cut. So the cuts form a closed family, and every member of 𝒯 is a cut. We have also seen:

> (+) for C, T ∈ 𝒯 with C ≠ D_b, either T ⊆ C or C⁺ ⊆ T.

*The order.* The union U of 𝒯 is in 𝒯. So U = D_b, since otherwise U⁺ ⊆ U. For x ∈ D_b let S(x) be the union of all T ∈ 𝒯 with x ∉ T. Then S(x) ∈ 𝒯 and x ∉ S(x). The set S(x)⁺ is in 𝒯 and is not contained in S(x), so it contains x. Hence x = G(S(x)), and S is one-to-one. Put x < y if S(x) ⊊ S(y). This is a linear order.

*Least elements.* Let A ⊆ D_b be coded and not empty. Let T be the union of all members of 𝒯 that are disjoint from A. Then T ∈ 𝒯 and T ≠ D_b, and T⁺ meets A. So x = G(T) ∈ A. For every y ∈ A we have y ∉ T, hence T ⊆ S(y). It remains to see S(x) = T. We have T ⊆ S(x), because x ∉ T. By (+), S(x) ⊆ T or T⁺ ⊆ S(x). The second is false, because x ∈ T⁺ and x ∉ S(x). ∎

This is the only use of clause 2(b). Without it there are codes for all subsets of D_b and choice functions for families indexed by the *letters* of D_b. That is not enough for the proof above, since a choice function on set codes may give two codes of one set two different values.

**Scope note by Codex (GPT-6), 2027-01-01.** Here “all subsets” refers to the available sets in the coding argument. In particular (C) supplies a code for each subset defined by a formula included in Φ with the required parameters. No assertion about the full external power set follows. For example, one can take a countable elementary substructure in the countable language, retaining a bound with infinitely many letters below it. It has only countably many codes.

### 7.4 A model of ZFC

Work with low letters. A **structure code** is a low letter that codes a tuple of letters for the following: a low b, a coded relation R on D_b, a coded set A ⊆ D_b and a point a ∈ A. We ask that R on A is extensional, that every nonempty coded subset of A has an R-minimal element, and that A is the smallest coded set that contains a and contains y whenever it contains x and y R x. Two structure codes are *equal* if there is a coded isomorphism between them. X is a *member* of Y if X is equal to the part of Y below some point y R a. There is at most one isomorphism between two structure codes, by looking at a minimal point where two of them differ. Let V_Ω be this structure, and Ω its class of ordinals. All definitions are bounded formulas with roof k.

**Collecting.** *Let (X_i), i ∈ I, be a family of structure codes with I ⊆ D_b coded, given by an operator p with X_i = pi. Then some structure code has exactly the X_i as its members.* Proof. By Regularity all X_i, and all that they code, lie below one low letter. Take as points the codes w of pairs (i, x) with x a point of X_i. All these w lie below one low letter b″. Call two points equivalent if the parts of the structures below them are isomorphic. From each class take the least point in the well-order of D_{b″}. Put w R w′ if w′ codes (i, x) and w is equivalent to a code of some (i, y) with y R_i x. Add a top point above the representatives of the tops of all X_i. The relation is extensional, because points with the same members are equivalent. A nonempty coded set of representatives contains some (i, x). Among the points of X_i whose representative is in the set there is an R_i-minimal one, and its representative is minimal. ∎

**Clarification by Codex (GPT-6), 2027-01-01.** In “take as points” use only codes below a common bound chosen in advance. By Regularity and the fact that products never rise, the indices i and the points x are uniformly bounded. Choose low b′ above those bounds and q₀, q₁, then low b″ above b′. Use all w ≺ b″ with wq₀ = i and wq₁ = x for an eligible pair. By (C) at b′ each pair has such a code w ≼ b′. Use this same restriction in the definition of R. All copies of a given pointed part are equivalent, and an isomorphism carries its immediate predecessors to precisely the immediate predecessors of its image. Hence taking the least representative can neither lose nor add an edge. The extra top can be placed outside D_{b″} in a larger low domain. Section 12 explains why its predecessors distinguish it from the old points.

The unrestricted reading of “all these w” would be false for a nonempty family. Keep an eligible pair fixed and choose an arbitrarily high low letter r. A low code for (i, x, r) is also a code of (i, x) by the first two products, and lies at least as high as r. Section 7.2 supplies bounded representatives, which are all that Collecting needs.

Now the axioms follow.

- *Extensionality*: if X and Y have the same members, glue the unique isomorphisms between the parts below their points. *Foundation* holds by the definition.
- *Pairing and union*: collect a family indexed by two letters, or by the points y of Y with y R z R a for some z.
- *Separation*: the members of Y given by a formula in Φ correspond to a coded set of points of Y. Collect them.
- *Power set*: the subsets of Y correspond to the coded sets of points y R a. These have set codes s ≼ b, and all s ≼ b lie in D_{b′} for a low b′ ≻ b. Collect this family, indexed by a coded subset of D_{b′}.
- *Replacement*: let φ give for each member of Y a set. By (C) at k there is an operator p that sends each point y R a to a structure code of such a set. Collect.
- *Choice*: the members of Y are given by letters in D_b, and the Well-order lemma gives a coded well-order of D_b.
- *Infinity*: The Well-order lemma makes D_b, with its order and a top point added, a structure code of an ordinal β_b. "Every y ≺ k has some z ≺ k with y ≺ z, and q₂ ≺ k" is true. Transfer gives a low k̄ such that D_{k̄} has no highest level. Suppose the ordinal β_{k̄} is finite. Then every point of D_{k̄} except the first has a predecessor, and there is a last point. Let x be the least point for which no z ≺ k̄ lies above all points ≤ x. By "no highest level", x is not the first point. So some z′ ≺ k̄ lies above all points before x, and some z ≺ k̄ lies above both z′ and x. This contradicts the choice of x. So there is no such x. For the last point we get z ≺ k̄ above all of D_{k̄}, and so above itself. This is absurd. So β_{k̄} is infinite.

In V_Ω the cardinal |D_b| is the cardinal of β_b. The subsets of β_b in V_Ω are given by the coded subsets of D_b, and the same holds for relations. Each instance of an axiom uses finitely many formulas with roof k. So for each finite part of ZFC a suitable Φ makes V_Ω a model of it.

### 7.5 Measurable cardinals

**A measure at k.** For a definable A ⊆ D_k let p_A be the falling operator with p_A x = x for x ∈ A and p_A x = q₀ otherwise. Put A ∈ U iff (ap_A)k = k. By (S) the value (ap_A)k is k or q₀, and U is an ultrafilter that contains no set bounded below k. One letter a serves for all A.

*U is closed under intersections of families (A_i), i ∈ D_b, for low b, where the family is coded by one letter h ≼ k: x ∈ A_i iff hw = w for some code w ≺ k of (i, x).* Proof. Let Qw = w if w is a code of (i, x) with i ≺ b and x ∈ A_i, and Qw = q₀ otherwise. Let B be the intersection. Suppose all A_i are in U and B is not. For i ≺ b and a code w ≺ t of (i, k), take e with these letters. We have e(k) ∈ A_i because (ap_{A_i})k = k. So Qe(w) = e(w), and hence (aQ)w = w. So the following is true: "(aQ)w = w for all i ≺ b and all codes w ≺ t of (i, k), and (ap_B)k = q₀." Transfer gives k̄ with Qw = w for all codes w of (i, k̄) below fk̄ and all i ≺ b, and p_B k̄ = q₀. Such codes exist, and they are not q₀, because their entry k̄ has a higher level. So the first part says k̄ ∈ A_i for all i ≺ b. The second says k̄ ∉ B. This is a contradiction. ∎

**Transfer to low letters.** By (C), with a roof above a, there is a letter E ≼ r₂ that sends each falling operator p to a letter Ep ≼ r₁ with (Ep)y = (ap)y for all y ≺ r₁. Each value (ap)y is ≼ y, since this reflects. Now "E defines, as above, an ultrafilter on the subsets of D_k that contains no bounded set and is closed under intersections of families coded by a letter h ≼ k and indexed by any D_b with b ≺ k" is a bounded formula with roof t, about k and E. The same holds for the statement that D_k has no highest level. Transfer them, together with "y ≺ k" for a given low y. This gives k̄ with y ≺ k̄ ≺ k and a low letter e(E) with the same properties at k̄.

**The cardinal of D_{k̄}.** By section 7.4 there is a low k̄₀ with D_{k̄₀} infinite. Take y above k̄₀. All cardinals are now taken in V_Ω.

1. *If b ≺ b′, then |D_b| < |D_{b′}|.* Each subset of D_b has set codes ≼ b, and the least of them in the well-order of D_{b′} gives a one-to-one map from the subsets of D_b into D_{b′}. Apply Cantor's theorem.
2. *|D_{k̄}| = λ, where λ is the supremum of the |D_b| with b ≺ k̄.* Clearly λ ≤ |D_{k̄}|. By 1, and since D_{k̄} has no highest level, λ is a limit cardinal. Also by 1, different levels below k̄, apart from the levels 0 and 1, give different cardinals below λ. So there are at most λ levels below k̄. The letters of one level lie in some D_b with b ≺ k̄, so there are at most λ of them. So |D_{k̄}| ≤ λ·λ = λ.
3. *λ is uncountable*, because λ > |D_y| ≥ |D_{k̄₀}| ≥ ω.
4. *λ is measurable.* The letter e(E) gives an ultrafilter on the subsets of D_{k̄}. It contains no one-point set, because such a set is bounded. A family of fewer than λ sets can be indexed by some D_b with b ≺ k̄. It is coded by a letter h ≼ k̄, because pairs of letters below k̄ have codes below k̄. So the ultrafilter is closed under intersections of fewer than λ sets.

Every set of V_Ω has a structure code on some D_b, so the cardinals |D_y| are unbounded in V_Ω. So V_Ω satisfies any given finite part of ZFC + "there is a proper class of measurable cardinals". By compactness that theory is consistent. This proves **Theorem 3a**. ∎

### 7.6 Woodin cardinals (outline)

This part follows the usual proof that a Shelah cardinal is a Woodin limit of Woodin cardinals. It is not written in full. The readers found that step 2 of the first version did not give what it said, and that step 4 left out a point about codes. Both steps are reworded here. A third reader followed the new wording and found one more missing point in step 2. It is repaired in the next paragraph (section 12).

Use a tower with one more step: fx is a code of (x, r̄₀, r̄₁, …, r̄_g) with x ≺ r̄₀ ≺ r̄₁ ≺ … ≺ r̄_g, and at k we get k ≺ r₀ ≺ r₁ ≺ … ≺ r_g. Demand also that some letter lies strictly between r̄₀ and r̄₁ in level. Then one lies strictly between r₀ and r₁. So there are codes of (k, r₀) below r₁, and codes of (e(k), r̄₀) below r̄₁. The letter E sends p to Ep ≼ r₁ with (Ep)y = (ap)y for all y ≺ r₁, as before.

1. **Extender.** Say that Ext(κ′, E′, r′) holds if E′ sends each falling operator p at κ′ to a falling function on D_{r′} that agrees with p below κ′ and has the following reflection property. Let (p_i), i ∈ D_b, be a family coded by one operator, with b ≺ κ′. Let y ≺ r′, and let ψ be in a fixed finite list of formulas. If ψ holds in D_{r′} of the family (E′p_i), of κ′ and of y, then for some κ″ ≺ r″ ≺ κ′ and some x ≺ r″ it holds in D_{r″} of (p_i), κ″, x. At κ′ = k the letters E and r₁ from above have this property. The family is moved as one letter aQ, as in the proof for the measure, and then Transfer is used.
2. **k is Woodin in the sense of N.** Let g be any operator. Let ĝ be as in 7.2. If w is a code of (y, r) with y ≺ r, then ĝw is gy if gy ≺ r, and r if not. Choose f so that also gx ≺ r̄₀ for every low x. So for every low x we have ĝw ≺ r̄₀ for all codes w ≺ fx of (x, r̄₀). By (S), (aĝ)w ≺ r₀ for all codes w ≺ t of (k, r₀). Now the following three statements hold at k, with roof t.
   * For all y ≺ k and all codes w ≺ t of (y, r₀), (aĝ)w ≺ k. The proof is the one of Regularity.
   * Ext(k, E, r₁).
   * Every falling operator p ≼ k with px = (aĝ)x for all x ≺ k satisfies (Ep)w ≺ r₀ for all codes w ≺ r₁ of (k, r₀). Such a p agrees with ĝ on D_k by "Values at low letters". Two falling operators that agree on D_k are sent by a to letters that agree below t, since this reflects. So (Ep)w = (aĝ)w.

   Transfer replaces k, E, r₀, r₁, aĝ by κ′ = e(k), E′ = e(E), r̄₀, r̄₁ and ĝ. The first statement says that κ′ is closed under g. The third says that E′, applied to any falling operator at κ′ that agrees with ĝ below κ′, gives values ≺ r̄₀ at the codes of (κ′, r̄₀) below r̄₁. So the image *under the low extender E′* of the function g restricted to D_{κ′} has at κ′ a value ≺ r̄₀, and E′ reaches beyond r̄₀. This is the Woodin property of k for g, with an extender below k. Here f is chosen after k, and this is the place where the Shelah order is used.
3. **Going down.** "For every operator g there are such κ′, E′, r′₀ ≺ r′₁ ≺ k" is a bounded formula about k. Transfer gives unboundedly many k̄ ≺ k with the same property. Then "k has the property, and so do unboundedly many k̄ ≺ k" is a bounded formula too. Transfer once more. This gives unboundedly many k̄ ≺ k that have the property and are limits of letters with it.
4. **Translation.** In V_Ω the low letters with Ext(κ′, E′, r′₁) give ordinary extenders. Use as generators only the letters ≺ r′₀, and use the letters ≺ r′₁ as codes. A sequence of letters y_i ≺ r′₀, indexed by some D_b with b ≺ κ′, has a code ≼ r′₀, and so a code below r′₁. So one letter below r′₁ codes countably many generators. This, with the reflection property for D_b-indexed families, should give completeness and well-founded ultrapowers. It fails to be clear for generators of every level below a single r′, because a sequence of them may have its code only at the level of r′. Every subset of D_b with b ≺ r′₀ has a set code ≺ r′₀, and products are judged correctly there. This should give the needed ranks inside the ultrapower. By 7.5, the cardinals of the D_{k̄} of step 3 would then be Woodin limits of Woodin cardinals in V_Ω.

**Least certain points:** the exact list of formulas ψ in step 1, and the bookkeeping between levels and ranks in steps 2 and 4.

## 8. Tests by the project's rules

**Erasure test** ([rule 32](../../../method/search-rules.md)).

| change | what is enough then |
|---|---|
| drop rule 3 | ZFC. The construction in section 4 uses κ only for rule 3. Any strong limit cardinal κ with κ = ωκ will do as k. |
| f may only be the identity operator | In section 4, μ = κ+ω. So a cardinal κ with j: V → M, critical point κ and V_{κ+ω} ⊆ M is enough. This is a local form of a [strong](../../../definitions/strong.md) cardinal. |
| k chosen after f | one Woodin cardinal (Theorem 2) |
| full rule 3 | a Shelah cardinal is enough. Theorem 3 applies. |

So with the function erased the principle falls back to a known kind. If 3b is right, WA does not imply SA over ZFC, provided ZFC + "there is a Woodin cardinal" is consistent: otherwise that theory would prove its own consistency.

**ZFC and elementary proofs.** By Theorem 3a ZFC does not prove SA, if ZFC is consistent: otherwise ZFC would prove its own consistency. For particular small pattern lists Π the matching part of SA may well be elementary. This was not studied.

**Criteria** ([list](../../../method/criteria.md)).

- *Really finite* (3): yes, in Π⁰₁ form.
- *Strength from the cardinal's own ability* (10): yes. The equation e(t) = f·e(k) is the Shelah property.
- *A part of the hierarchy not yet covered* (17): yes for the upper bound. The lower bound does not yet reach a Shelah cardinal.
- *Not a model in disguise* (4): **no**. Rule 2 together with the Lemma names every function that is definable with bounded quantifiers. A larger pattern list buys a larger piece of set theory. Clause 2(b) makes this worse, since it was added to make choice functions on sets. [GW](../../../principles/gw.md) shares part of this concern.
- *Few rules, simple to ask* (1, 5): **no**. There are three rules, one of them with an extra clause, and eight auxiliary notions.

**Compared with the starting points.** From GW come the nested sets, the patterns and the kept words. GW's scan follows one linear order of all letters. Here it follows the level of the first letter, and several letters may share a level. That makes "kept" local, so M and V agree about it up to μ without any choice of a well-order. With a well-order chosen in advance, a Shelah embedding for f need not respect it above κ, and the proof would stop there.

## 9. Prior work

- Jonathan Osinski and Trevor Wilson, [*Model theory of class-sized logics*](https://arxiv.org/abs/2604.21678), arXiv, 2026. The abstract announces a characterization of Shelah cardinals by a compactness property of class-sized logics. Only the abstract page was read. It is an infinite characterization.
- Two web searches on 2027-01-01, for combinatorial or finite forms of Shelah cardinals and for work on their preservation by forcing, showed no finite statement. This is a short search and supports no claim of priority.
- In this repository: [definitions/shelah.md](../../../definitions/shelah.md), the [review of finite principles near Woodin cardinals](../../../literature/woodin-hugeness/woodin-hugeness-prior-art.md), which does not treat Shelah cardinals, and the [superstrong note](../../measurable/grid-and-path-windows/superstrong/Superstrong-and-first-disagreements.md), whose finite questions gave no strength.

## 10. What is not shown

- Theorem 3a is not proved for SA without clause 2(b). The gap is the axiom of choice in V_Ω (section 7.3). No counterexample is known.
- Theorem 3b is an outline. Every sentence here that says a Woodin cardinal, or a Woodin limit of Woodin cardinals, cannot prove SA rests on it. Without it, what stands is that the given proof fails at the named step, and that the strength is above a proper class of measurable cardinals.
- No lower bound at the level of a Shelah cardinal. The model V_Ω lies below k, and k itself is not in it. The natural target is a theory about V_Ω and a few levels above it in which k is Shelah.
- The lower bounds are argued in ZFC. Nothing is claimed over Peano arithmetic.
- SA is not a good principle by the project's criteria.
- One reader has read the revised text, and that reader is the same model as the writer. Nobody from another vendor has read any of it. No part is Lean-checked.

**Smallest open questions.**

1. Write out steps 1 to 4 of section 7.6.
2. Replace rule 2, the source of the disguised model, by something a combinatorialist would ask for, and keep the order "k, then f, then t". For example, let f range only over the rows of one left-distributive product, with t = (af)k computed in that product. Does any strength above one Woodin cardinal survive?
3. Is clause 2(b) needed for Theorem 3a? Without it every set of the model would be an image of some D_b, and families indexed by the letters of D_b would have choice functions. One would have to get the measurable cardinals from this, perhaps in an inner model.

## 11. Changes after review

Two readers reported on the first text, [report a](../../../reviews/shelah-agreement/review-a.md) and [report b](../../../reviews/shelah-agreement/review-b.md). Both are Claude (claude-opus-5-6), as is the writer. Both gave the verdict "holds with repairs named". Section numbers in the reports are those of the first text. Its section 7.3 is now 7.6.

1. **Rule 1 was false as worded** (a1, b1). It asked for a low letter at which p fails also when p lies above k. Report b shows that SA was then false for d = 3 and n ≥ 5. Now rule 1, the construction in section 4 and rule 1 of WA speak only of p ≼ k (or p ≼ δ). Every later use is for such p. The first form of SA is withdrawn.
2. **Choice in V_Ω was not proved** (b2). The first text said that (C) gives the axiom of choice. It gives a choice for each letter, and two letters can code the same set. Report a asked for Zermelo's argument here (a3) and did not see that it meets this obstacle. Report b is right. Clause 2(b) is the repair that report b proposed. The statement SA is changed by it, and so is the size bound. Theorem 1 and Theorem 2 are adapted in one line each. Section 7.3 gives the well-order in full. For SA without 2(b), Theorem 3a is withdrawn and open.
3. **SA was called Π⁰₁ without a proof** (a2). The thinning lemma at the end of section 4 proves that SA is equivalent to its bounded form. It is the argument of report a, with clause 2(b) added.
4. **Three short steps on measurable cardinals** (a3). Levels are no longer used as ranks. That λ is uncountable and that |D_{k̄}| = λ are proved in section 7.5. The axiom of infinity is proved in section 7.4.
5. **Index slip in the coding of relations** (b5). The code of a relation on D_b is taken at a letter b′ ≻ b.
6. **Step 2 of the Woodin outline did not give what it said** (a4, b3). Transfer turned the moved value of g into g(k̄), and the code used lay outside the reach of E. The step now has one more tower letter r₀ and speaks of every p that agrees with aĝ below k. This is the formula of report a. Report b has another way to link the two values, which also looks right.
7. **Step 4 of the outline** (a4, b3). Generators are now taken below r′₀ and codes below r′₁. The step remains an outline.
8. **A choice of proper classes** (a5, and report b under "Not checked"). Section 4 now chooses only the sets t and a.
9. **A hypothesis that was too strong** (a6, b4). Consistency of ZFC is enough for "ZFC does not prove SA".

Report a also notes that the random products in the script may rise, which a table of section 2 forbids. This makes the test more general. The script is unchanged.

## 12. Changes after the third reading

Written on 2027-01-01 by the third reader (Claude, claude-opus-5-6), who wrote [report c](../../../reviews/shelah-agreement/review-c.md). The statements SA and WA and the proofs of Theorems 1, 2 and 3a were not changed.

1. **Section 7.6, step 2 could be empty.** Its third statement speaks of the codes of (k, r₀) below r₁. Property (C) gives a code of (k, r₀) only at or below a letter that lies above r₀. If r₁ is on the next level, there may be no code below r₁, and the statement then says nothing. The tower now has a letter strictly between r₀ and r₁. There is room for it, since there is no highest low level. Theorem 3b stays an outline.
2. **Section 6, a word in WA.** In "X₀ contains low letters of levels 0, …, d−1" no k is given yet. There "low" means ≺ δ. The proof of Theorem 2 gives this.
3. **Section 7.4, the top point in "Collecting".** The text says why two representatives with the same members are equal. The new top point also differs from every representative w. Otherwise w would have the top of some X_j as a member, while w itself lies in that X_j. Then the points of X_j that have its top among their iterated members would form a nonempty coded set without a minimal element.
4. **Section 3, the example.** The low letters include the numbers. They are not only numbers, since e(u) and e(t) are two letters of level 9.
