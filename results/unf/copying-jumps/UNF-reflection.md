> **Provenance.** Imported 2026-12-31. Source: branch cardinals/vopenka-copying-jumps, commit 14730b01e769, path jobs/2026-12-28-vopenka-copying-jumps/UNF-reflection.md in the project's private working repository. Written 2026-12-28 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: none. Not peer reviewed.

# A lower bound for copying jumps

Research draft · Paper argument, not Lean checked · 28 December 2026

**Claim.** Over PA, [UNF](Normal-forms.md) implies uniform Π⁰₂ reflection for PA. The proof already works for the weaker copying question with arbitrary marks, without the unique normal form condition. In particular, assuming PA is consistent, PA does not prove either existence principle.

**Quantitative form.** Given a proof of totality and an input x, we can compute a threshold k by primitive recursion. Every system with k marks has at least as many points as needed to bound an actual output on x. Thus the minimum size of a k-mark system eventually dominates every PA-provably total function, assuming the systems exist. See §7 for the diagonal argument.

The method is based on [Hu, §§5 and 8](https://hexagonmath.org/pdf/2612.03816v1#page=11). In particular the compression argument follows Lemma 5.4 and the numerical induction follows Lemma 8.2. The new step is obtaining the finite geometry from jumps which cannot act twice on a moved point. It uses a separate witness for **every ordered pair** in a finite array. A second change is to advance one column before replaying the chain that witnesses the presence of a number.

## 1. The exact hypotheses

Use a finite chain X and finitely many strictly increasing maps f with domain the prefix through A(f), endpoint B(f) = f(A(f)), first moved point c(f) and f(c(f)) > A(f). For B(g) < A(f) require some h with

    c(h) = f(c(g)),  A(h) = f(A(g)),  B(h) = f(B(g)),
    h(f(x)) = f(g(x))    for x ≤ A(g).

Write f ∗ g for a chosen such h. This proof needs neither uniqueness nor injectivity of the choice, nor left distributivity on labels. The displayed square on points is essential.

Require k ordered marks starting with the least point such that, at each consecutive pair b < d of marks, for every point a < b there is an f with c(f) = a, A(f) = b and B(f) < d. We use arbitrary lengths k. In UNF take the roots as marks. The least point is always a root.

A word of jumps acts rightmost first, with identity allowed. Its natural domain is a prefix. If a word J is defined through B(g), successively copying g under its letters gives an arrow with critical point J(c(g)), domain endpoint J(A(g)), endpoint J(B(g)) and square on J-images, **provided every application has strict room**. Below we always use B(g) strictly below a point in the domain of J. Strict increase preserves that slack at every step.

## 2. Wide arrays

A column S of height H is a strictly increasing list S[0], …, S[H]. For H ≥ 3, use columns

    B = S⁰ < S¹ < … < Sᴸ,

where one column lies entirely below the next. For each i < j and each position 1 ≤ r ≤ H require a **single jump** f with

    f(Sⁱ[p]) = Sʲ[p]    for p < r,
    A(f) ≥ Sʲ⁻¹[H],     B(f) < Sʲ[r].

If i > 0, require c(f) > Sⁱ⁻¹[H]. For i = 0 require c(f) = B[0]. The domain condition refers to the column immediately before the **target**, even if it lies far beyond the source. The fixation condition refers to the column immediately before the **source**. We can discard arbitrary nonbase columns, keeping all the witnesses needed for the remaining pairs.

**Construction.** A sufficient mark count is H + 2 + L(H + 1). Start with the first H + 1 marks as B. Use the next mark as the first working domain. To append the first target take a jump there of critical point B[0]. For a later target, let S be the current last column and take a jump J at the next working mark above everything used. Choose its critical point equal to the minimum of the domain endpoints of the incoming witnesses to S. This minimum lies strictly above the preceding column if we arrange strict domain slack, and below S[0]. It suffices to maintain the strict version A(f) > Sʲ⁻¹[H] throughout the construction. In particular J fixes every earlier source pointwise.

For the inductive construction keep an extra full witness from each earlier source to S, mapping all H + 1 entries and ending below the working mark. Include their domains in the minimum. Start the new column at W = J(S). Use J as the full witness from S, and J ∗ f for the old full witnesses f. These map the required columns by the square. The new domains of the latter are J(A(f)) > A(J), which is the essential gain. All full witnesses have domains below W[0], since their critical points are at most the starts of their respective sources. Their endpoints lie below the next mark.

Now, for r = 1, …, H, save the current full witnesses as the position-r witnesses. Take K at the next unused working mark, with c(K) = W[r]. Replace W by K(W) and each current full witness f by K ∗ f. This leaves the sources, domains, critical points and first r target coordinates unchanged. The new W[r] is strictly above every saved endpoint, and later edits leave it fixed. Keep the final full witnesses as well. This costs H + 1 working intervals per new target, including the initial jump. The extra full witnesses can be discarded once construction ends.

**Transport.** Allow any word defined on the points being used and fixing B pointwise. It sends a whole array through its last coordinate to another such array. To see this, copy the position witnesses one letter at a time. Their endpoints are strictly below their targets' indicated coordinates. All the inequalities and the required fixation follow by strict increase and the critical point equation. In particular the extra full witnesses need not survive.

## 3. Numerical domains

A short edge U → V between height H−1 columns requires separation and, for each 1 ≤ r ≤ H−1, a witness f with f(U[p]) = V[p] for p < r, A(f) ≥ U[H−1] and B(f) < V[r]. Require c(f) ≥ B[0]. No other fixation or nonadjacent witnesses are required. Write B⁻ for B without its last point.

A number n is present at time t if some chain of n short edges from B⁻ has its final column strictly below t. The possible numbers are an initial segment bounded by |X|, by separation. At genuine nonbase columns we take t = S[0]. Presence persists as t increases and under every allowed word. It is decided by a finite search.

Two observations will be used for columns S, V, W following B in this order.

1. If n is present at S, there is an n-edge short chain **starting at V⁻** ending below V[H]. Its edge witnesses fix all points below V[0]. Indeed the position-H witness Q from B to V has domain through S[H]. Apply it to the original short chain. Each copied critical point is at least Q(B[0]) = V[0], and the end of the chain is at most B(Q) < V[H]. Although Q moves B, this particular use of Q acts only on geometry.
2. Prepending B⁻ → V⁻ gives presence of n+1 at W. The prepended edge uses the ordinary position witnesses from B to V.

This is why n may be much larger than the number of full columns supplied by the construction. We do not pay one original column per numerical induction step.

## 4. Tests and compression

A test of rank r ≥ 1 uses the prefix T[0], …, T[r] of the current column. Tests are defined even on prefixes outside the array. For the arithmetic proof their parameters are actual numbers. They are preserved under simultaneous allowed actions, and under increasing the last coordinate alone. We only ask this for prefixes above B. Parameters in a proof assignment must be present at the first column where they are used.

Use ordinary arithmetic truth for primitive numerical atoms, evaluated on the given numbers, with rank 1. Include a test for presence, also of rank 1. A conjunction uses the maximum rank. An existential quantifier ranges over the numbers present at T[0], with the same rank as its operand. For a test P of rank r, let KP have rank r+1, with

    KP(T)  iff  for every allowed J defined through T[r+1],
                 P is false at J(T[0]), …, J(T[r]).

Composition gives covariance of this operation. Raising the last coordinate restricts the words being tested. Interpret negation by K. The signs +A and −A mean the test of A and its K, respectively. They are immediately incompatible by the identity word. Neither need hold at an isolated column.

A test passes from S to T using the position-r witness from S to T. That jump acts on the whole old prefix, matches its first r entries and sends the last below T[r]. Apply covariance, then increase the final coordinate. The same proof applies along a short edge whose witnesses fix B, within the available height.

A list Γ **closes in m edges** at a specified minimum height if there is no array of that height or greater with at least m edges after its first ordinary column, with all of Γ true there on a present assignment. B is retained ahead of that column. Height bounds below can always be increased. Include parameter presence among retained tests.

**Compression rule.** If Γ together with a test P on a fresh present tuple closes in m edges, then along m+1 edges from a realization of Γ we obtain at the last column K(∃z P), with the tuple z bound over the present numbers. The binder can be empty. Fix r equal to the rank of P, and take height at least r+1 and every rank used.

Indeed, write the ordinary columns as T⁰ through Tᵐ⁺¹. A failure gives a word J through the final coordinate of index r+1 and a fresh tuple at the resulting time. Use the position-(r+1) witness Q from T⁰ to Tᵐ⁺¹. It fixes B, acts through Tᵐ[H] and has endpoint below Tᵐ⁺¹[r+1]. Thus JQ transports the first m edges and their base data. The new first column agrees through index r with the prefix used for the failure. In particular the very same tuple is present there. Covariance retains Γ at that column. This contradicts closure.

Consequently, if Γ,+A closes in m and Γ,−A closes in l, then Γ closes in m+1+l. Obtain −A by compression and use the remaining l edges. This is the case split used below. No completeness of the two signs at a single finite column is assumed.

## 5. The numerical induction axiom

Use unary formulas D(i) with other parameters suppressed. Put a(i) = +D(i), of rank q. Write Succ for the ordinary successor graph. The following list closes with just **one** ordinary edge, at H ≥ q+3 (and enough height for the displayed tests).

    a(0),  K a(n),  K ∃i,j (Succ(i,j) ∧ a(i) ∧ K a(j)).

Here and throughout, a displayed number variable is present. Zero can be supplied by a variable satisfying the zero predicate. If n = 0 the clash is immediate. Otherwise pass all three tests, including K a(n), from S to V. By §3 take n short edges from V⁻. Carry the first and third tests throughout. We show that a rejection at i+1 gives a rejection at i at the next short column. All numbers up to n are still present.

Let U → T be that edge. For any allowed J through T[q+1], let Q be the position-(q+1) witness. It fixes B and is defined through U[q+2]. All its outputs are below T[q+1]. If a(i) held at JT, it would hold at JQU, since the prefixes agree through q. At JQU we also have K a(i+1) and the third test by covariance. The pair i,i+1 violates that test at the identity. Thus K a(i) holds at T. At the end K a(0) contradicts a(0).

## 6. From proof codes to closure bounds

Here are details specifying a convenient proof system so that the uniformity claim can be checked. Use classical first-order logic with contradiction sequents, written as lists of simultaneous signed assumptions. Use variables as individual arguments, with arithmetic operations presented by graphs. Negation, conjunction and existence suffice. A proved sentence A is a refutation of the assumption −A. Extra free variables in a conclusion range over present assignments.

The following are the usual signed tableau rules with cut. Each rule converts closure bounds on its premises to one for the conclusion, as follows.

* Identity, an actual false primitive atom, or the negative of an actual true atom closes in zero edges. Primitive atoms on numbers have invariant, ordinary truth values. Equality and substitution are literal on numbers.
* Weakening, exchange and contraction cost nothing. Cut on A is the case split of §4.
* Positive negation is negative occurrence of its operand. For negative negation, if Γ,+A closes in m, obtain −A after m+1 edges, contradicting −(¬A). This uses persistence of the latter.
* A positive conjunction is simultaneous occurrence of both operands. For a negative conjunction split on the two operands. The two negative branches are the given refutations. The all-positive branch closes by identity.
* A positive existential yields a fresh present witness at the very same column. For a negative existential and an already present substitution variable, split on its instance. The positive branch violates the denial at the identity, and the negative branch is the given refutation. The same rule works with a specified numeral when its presence is known. Variable renaming and capture-free variable substitution commute with evaluation by induction on formulas.
* If a temporary fresh variable does not occur in the old assumptions, nonemptiness of the domain allows it to be chosen. Zero is present above B. If a proof uses an extra free parameter in an intermediate cut, include it in the assignment or close the proof universally first.

For clarity about the nonlogical axioms, use the total single-valued graphs of zero, successor and a fixed finite list of primitive recursive functions, with their defining equations. Take the usual discrete arithmetic axioms, including predecessor for nonzero numbers, in relational form, and the induction schema. Fix this signature, including the computation checker of §7 and its constituents, before quantifying over proof codes. The following verifications give closure of the failure of each axiom. To use an axiom A in a refutation of Γ,+A, split on A and use its verified closure of −A for the other branch.

* Correctness of primitive graph equations on any supplied values is literal. This includes the recursion equations when formulated as implications between graphs with value variables. Predecessor exists in the present initial segment. Successor totality follows from §3 after two edges. A denial of a witness persists to the later column and fails at identity there.
* For function composition, infer totality in the ordinary proof calculus using totality of the constituents and the equation for the composite. If the latter is a graph implication whose conclusion involves its output, use the constituent's last output as that value. For primitive recursion, prove totality by induction on the recursion argument, using totality of the initial and step functions and the graph equations. The finite derivations are uniform in the definitions. Equivalently, take these individual graph implications as axioms and derive all totality claims this way. Projections and zero have immediate witnesses. Successor and zero together supply each fixed numeral by a finite iteration.
* In the induction rule, a counterexample to the universal conclusion supplies n. The other hypotheses are precisely those of §5, writing the step as absence of a successor pair where the formula first fails. The displayed-list refutation yields the usual axiom by the logical rules. One can use its universal closure with arbitrary parameters. All ordinary formulations interconvert by classical logic and graph totality.

This relational calculus is an ordinary presentation of PA. To convert a Hilbert proof, put graphs on the nodes of each term tree with fresh value variables and existentially bind the intermediate results. Totality and uniqueness give the substitution lemmas by induction on the tree. For a universal instantiation by a term first choose its graph value, then use variable instantiation. Propositional axiom templates have fixed refutations by splitting on their letters. Modus ponens uses cuts and generalization uses the fresh-variable rule. Induction translates to the induction schema for the translated formula. These are primitive recursive proof transformations. Ordinary classical changes of connectives work at the proof level. We do not identify classically equivalent tests pointwise.

## 7. Output extraction and formalization

First use the form of totality whose conclusion is

    ∀x ∃y,z Acc(e,x,y,z),

where Acc is a fixed primitive recursive predicate verifying an accepting computation with output y and certificate z. It can be a function graph with a designated true output. Its defining equations and totality have the fixed treatment in §6. Represent the program numeral e by a variable with the finite numeral graph as assumptions. From the proof obtain a refutation of that graph together with −∃y,z Acc(e,x,y,z), with x free. Let m and H be its edge and height bounds. Increase H to at least 3. Use enough preliminary ordinary columns that x and all numeral graph values are present at the start of the refutation. Starting with zero, two edges per increment suffice. Keep B when dropping these preliminary columns.

For example, with u the maximum of x and the needed numeral values, use L = 1 + 2u + m ordinary columns. The count in §2 suffices. If no y,z ≤ |X| pass the check, the negative existential holds even under every permitted action, since at every resulting prefix the present numbers are bounded by |X|. We would have the refuted list. Thus there is an actual accepting computation bounded in this sense.

To obtain the uniform Π⁰₂ version, use a program searching successively for the existential witnesses and checking its bounded matrix. Tuples can be enumerated by standard sequence codes. PA verifies the compilation by induction on bounded formulas, recording the term values and the answers on bounded intervals, including the empty interval. At a bounded quantifier concatenate the finite computation traces for the instances. This gives, uniformly, proofs of termination and correctness of the matrix check. From a proof of ∀x ∃y θ(x,y) with bounded θ one gets a proof of the corresponding totality assertion and an accepting computation gives a true bounded instance. Multiple input variables and numeral parameters use pairing or lists. Empty blocks are harmless.

All of the foregoing can be carried out on internal codes in PA. In particular the closure predicate need not use a satisfaction predicate for arbitrary arithmetic formulas. A test is evaluated over one finite system, by recursion on its syntax, on the finite list of legal prefixes, assignments and actions. The action list is the closure of the partial point maps under composition, retaining the domain as part of each map. It has at most (|X|+1)^|X| entries, using a failure symbol. Store words when maps are first found. Chain existence for presence uses separated columns and is bounded by |X|. The universal quantification over systems in a closure bound is an ordinary fixed arithmetic formula. PA induction on proof lines applies to this same formula for all lines, even in a nonstandard proof. The edge bounds use sums and increments, the heights use maxima and increments. Checks of side conditions and the proof transformations above are primitive recursive. This is a paper formalization argument, with no claim of a verified proof assistant implementation.

**Consequences.** PA proves that arbitrary lengths of the marked systems of §1 imply uniform Π⁰₂ reflection for PA, hence consistency of PA. The same follows from UNF. If PA is consistent, neither existence statement is provable in PA.

There is also a growth conclusion. Suppose systems exist at all lengths and let s(k) be the least number of points of a system with at least k marks. This is nondecreasing. Take a PA-provably total function f, with a fixed proof. For an input u the number of marks sufficient to bound the output is ≤ C(u+1) for some constant C depending on that proof, by the displayed counts. Apply the same argument instead to the PA-provably total function

    g(u) = 1 + max { f(i) : i ≤ (u+1)² }.

Use the constant for g. For sufficiently large k, take u = floor(√k). Then C(u+1) ≤ k and k ≤ (u+1)². Thus s(k) ≥ g(u) > f(k). This also bounds the minimum size of UNF systems from below. This argument does not require monotonicity of f.

## 8. A ramified extension

There is a second use of the wide arrays. They compress a high-rank predicate of numbers to a rank-one membership test, at the cost of a new anchor column. Here is an explicit theory for which the reflection proof extends. I make no claim about its exact proof-theoretic ordinal or that it separates from PA for arithmetic consequences.

Take number arithmetic and sorts S₁, S₂, … of predicates on numbers. Use number equality, and only the membership relation for each predicate sort. Do not take equality of predicates as primitive. Allow induction on numbers for **all** formulas. For each i ≥ 1 include

    ∃Z in Sᵢ  ∀n ( Z(n) ↔ φ(n) )

with parameters universally closed, provided all predicate variables of φ, free or bound, have sort strictly below i. This is ramified comprehension. It allows numerical parameters of arbitrary size. In particular it does not assert that Sᵢ contains the jump of each of its own members.

For a proof using sorts through s, retain s additional anchor columns C₁,…,Cₛ between B and the ordinary columns. Array witnesses link every ordered pair as before. When forming a subarray always retain the anchors. The allowed words still fix only B. They transport the anchors along with the current column. A passage witness between ordinary columns fixes all anchors. The short numerical induction chain in §5 fixes them too, because its critical points are at least V[0].

For Sᵢ take the finite domain of **all** Boolean tables

    P(C₁,…,Cᵢ, t₀,t₁, n)

on ordered separated anchor tuples above B, t₀ < t₁ above the last such anchor and 0 ≤ n ≤ |X|. Require covariance under simultaneous allowed words acting through t₁ and monotonicity in t₁. The anchors here are input variables of the table. The domain does not depend on their currently chosen values. A predicate variable names a whole table and keeps that table unchanged under every action. Its membership test at T uses T[0],T[1]. Include the constantly false table. In syntax evaluation an existential predicate quantifier ranges over the whole corresponding domain. Thus the signs, passage, compression, cuts and the numerical induction argument all go through. In particular an assignment to a fresh predicate variable in a failed command works on the transported first column because the anchors there agree as well.

Here is the missing step for comprehension. Fix the formula, its parameters and their tables within the trial. Let A be its positive test of rank r. Because the formula uses only lower sorts, A depends only on the anchor columns strictly before C = Cᵢ. Its definition makes sense on all such earlier tuples even if later anchors have never been specified. Use H ≥ r+2. At arbitrary arguments for a proposed Sᵢ table put P true exactly when there is a nonempty word W of jumps such that

* W is defined through C[r+1], and every constituent jump has endpoint strictly below t₁.
* W(C[0]) = t₀.
* A holds at the prefix W(C[0]), …, W(C[r]), with the earlier anchor inputs unchanged and numerical argument n.

The word W is auxiliary and need not fix B. Variables of the defining evaluation that are numerical parameters are read at their actual values, even off the prefixes where they were originally present. Arithmetic atoms have that meaning and all bindings still use the presence test. Primitive membership tables have entries for every numerical argument through |X|. The relational language suffices.

P is monotone in t₁. For covariance under L, replace each constituent f of W by the successive copies under L. The endpoint bound makes every such copy legal. The resulting word W′ satisfies W′L = LW on the source prefix. The earlier anchors move under L and the last bullet follows by covariance of A. This verifies membership in the enumerated domain of Sᵢ. The auxiliary word search is finite after closing the partial maps of the jumps with endpoint below t₁ under nonempty composition.

**Forward.** If A holds at S, then P holds at the next ordinary column T. Choose D from C to S at position r+2 and Q from S to T at position 1. The word W = QD works. D matches all entries through r+1 and ends below S[r+2]. Q is defined on those entries, ends below T[1], and fixes the earlier anchors. Apply covariance of A by Q.

**Reverse.** Suppose P and KA hold at T with a further ordinary column U. Take J from C to U and D from T to U, both at position r+2. J is defined through T[H] and fixes the earlier anchors. Copy the constituent jumps of the witnessing W by J to form W′. Then I = W′D is defined through T[r+1] and satisfies

    I(T[p]) = W′(J(C[p])) = J(W(C[p]))      for p ≤ r+1.

I fixes B and all the earlier anchors. Indeed D does, and every copied critical point lies strictly above A(J), hence above those anchors. By covariance under J the A from the last bullet holds at IT with the earlier anchors unchanged. This contradicts KA. The extra position r+1 in the word condition guarantees that I is legal for the denial, even though A itself sees only through r.

It follows that +A,−P closes in one edge, as does +P,−A. For a formal use of this comparison let F(n) be the Boolean formula expressing failure of equivalence. The list +F(n) closes with a uniform finite cost by case splits on A and P and the Boolean rules. Thus +∃n F(n) closes with the same cost. By compression the corresponding negation holds after that cost plus one edge. The table P is still the same witness there, since ordinary advancement fixes the anchors. A retained denial of ∃Z ¬∃n F(n) now fails at identity. This proves the comprehension axiom with a uniform finite bound.

Anchor columns can occur in transported copies of a trial. At every such trial the preceding construction of P still works. Nothing requires a table chosen in one incomparable trial to be used in another. Domain enumeration consists of a finite search over bit tables with finite covariance checks. Thus the §7 proof of uniform arithmetic reflection applies to this theory as well, increasing L by s for the anchors.

**Where the proof stops.** In the reverse calculation J moves C and I fixes C. Earlier anchors are fixed by both. If the formula defining P can quantify over the very sort Sᵢ being defined, the predicate tested at JWC can use J(C), whereas the denial transported by I uses C. The single position agreement on the current query does not give agreement on that additional argument. This is the point at which unrestricted second-order comprehension would need a new idea.

