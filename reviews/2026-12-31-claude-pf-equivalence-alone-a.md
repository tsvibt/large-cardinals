# Report: Partial Functions is equivalent to F over PA, judged on its own

Written by Claude (claude-opus-5-6) on 2027-01-01 from [F via partial functions](../results/f/partial-functions/README.md) (last changed at commit 1f9a2a7a0f14). Not peer reviewed.

Reviewer: Claude (claude-opus-5-6), an AI system. Not peer review by a person.

writer: OpenAI Codex (GPT model, version not stated)
reader: Claude (claude-opus-5-6), first of two readers of this claim, working without contact with the other
other vendor: yes
claim: PA proves, uniformly in k, that F(k) implies PF(k) and that PF(k+1) implies F(k). Hence PA proves that PF and F are equivalent.
verdict: holds as written

Errors: 0. Gaps: 0. Minor points: 1.

## The claim as I understood it

F(k) asks for a finite left-distributive table with a left identity e that every row fixes. The relation "applying row x three times to y gives e" must be a total preorder. There must be k distinct marked levels below the top. Every increasing triple of marks must be the first three levels visited by some row, starting from its own level. For every increasing quadruple, some row for its first three marks must also send **all** labels below the third mark to levels below the fourth.

PF(n) asks for N partial functions on {0,…,N−1}, each defined on an initial segment, with f_i∘f_j = f_{f_i(j)}∘f_i as partial functions. An undefined subscript means the identity. There must be n marked indices a, where f_a is defined exactly below a and has values below a. For marked a < b < c < d some i strictly between a and b must be defined exactly below c, with values below d, and must send a to b and b to c.

The claim has two parts. Each is a finite construction that turns one kind of object into the other. The number of marks is kept in one direction and drops by one in the other. PF and F are the statements for all n and all k, so the loss of one mark does no harm.

## Checked

I read the source from the question to the end of §2, and its section on scope. I compared its definition of F with [the original](../results/f/full-domain-triples/README.md#the-finite-question), and its statement of PF with [the principle page](../principles/pf.md). They agree. I reached the verdict before opening the source's [REVIEW.md](../results/f/partial-functions/REVIEW.md).

**Partial and total maps.** Sending undefined values to e, with e fixed, turns composition of partial maps into composition of total maps. Equality of domains is kept, because e is not a value of a partial map. The undefined subscript becomes the row of e, which is the identity. So law (1) is exactly left distributivity. The cases with e as a factor are trivial.

**§1.1, levels.** I rederived (6), the cut law and the strict increase of the action on levels. The bound g(i) ≥ i is a count of earlier levels, so it needs only finiteness. The three-step cut then forces a row to fix the levels below its own and to raise every other ordinary level. No step uses more than the F-table laws.

**§1.2, one root per level.** This is the step most likely to hide an error, since tied labels need not form a congruence.

- The generating pairs are tied, because tied roots cut at the same level.
- Left multiplication sends each kind of pair to the same kind.
- Right multiplication sends the first kind to the second.
- For the second kind with ry ≠ e, the level of y is below j. So j has an immediate predecessor i, and the row of y raises i to at least j. Then ry sends i to the top, hence also j, so (ry)r = e. This gives (ry)z = (ry)(rz) = r(yz), which is again of the second kind.
- If ry = e, then ty ties with e and equals e.

The class of e is a singleton. So every test "equals e" has the same answer in the quotient, and both marked rules pass to it. Formula (7) follows, because x r_I is a root at the right level and that level has only one root.

**§1.3, the list.** All labels of earlier levels come first, so each domain is an initial segment. The root of level I is defined exactly below its index, with values below its index. The witness x is not a root, since xx lies at an ordinary level. So its index lies strictly between a and b. Formula (7) gives the two prescribed values as equalities of labels. The row is undefined from c on, since g_x³ sends A to the top. Below c, rule 2 gives a value at a level below D. This makes the row defined there and bounds its value by d. Rule 2 for every label y, marked or not, is exactly what this step needs.

**§2.1, the set S.** Nesting of the sets B(x) uses only that the domains are initial segments. S contains e and is closed under every row. I checked both directions of (9). The converse uses the two equations of (8) in the right order: rx = e gives ry = e, and then U_x(r) = e removes the factor. Inclusion of nested sets is a total preorder, so S is an F-table. The sets B(x) range over the whole filled table, as the source says.

**§2.2 and §2.3.** A mark m has mm = e, so it lies in S and its row equals its cube. This gives (10). Both parts of (10) are used: marks lie at distinct ordinary levels, and a retained label lies below level c exactly when its number is below c. The witness i lies in S with r = a, and ties with a because both ai = e and U_i(a) = e. Applying row i to this tie gives the three levels. Rule 2 follows from the range condition of (2) and from (10) at d.

**Number of marks and order of quantifiers.** A triple among the first k marks has the last of the k+1 marks as its fourth point. A quadruple among the first k uses its own witness, which may depend on the fourth mark, as F allows. For k below 3 only distinct ordinary levels are needed. N = 0 is harmless.

**Base theory.** The quotient, the numbering and the set S are defined by bounded searches in a given finite table. The inductions are on finite sets. Nothing beyond PA is used.

**Computer checks, with scripts of my own.** They support the reading and prove nothing in general.

- The eight-row example satisfies (1) and (2), with exactly one witness, i = 3.
- For N = 0, 1, 2, 3 I listed all lists satisfying (1): 1, 2, 16 and 368. In each, S is closed, (4) is a total preorder on S, and (10) holds at every possible mark. S is a proper subset in 0, 1, 14 and 360 of them.
- For tables with 1 to 5 labels I listed all F-tables without the marked rules: 1, 1, 3, 25 and 363. In each, the relation of §1.2 is a congruence inside the tie relation, and the resulting list satisfies (1) and has the stated root rows. Every label with three ordinary levels in its trajectory gives the predicted two values. The quotient is proper in 0, 0, 1, 13 and 255 of them, so the delicate step was exercised.
- The Laver table on 32 residues without label 1, with marks at levels 0, 1, 2, 4, gives a list of 30 functions with marks 0, 15, 23, 29 and witnesses for (2). The reverse construction on it passes the checks of §2.
- The elementary examples without law (1) in the section on scope pass for n = 1 to 8.

## Not checked

- The linked write-up on canonical representatives ([probabilistic square roots](../results/f/probabilistic-square-roots/README.md), §2.1). I read that subsection, but relied only on the argument given in the source itself.
- The bounds that PF takes over from F, and the remarks on coimages and on the literature. The equivalence does not use them.
- The source's script `check.mjs`. I did not run it, and read only its first part. The counts that its review reports for N up to 3 agree with mine.
- The two earlier reports that read this equivalence together with FC. I did not open them.
- No formal derivation in PA was written out. There is no Lean proof.

## Findings

1. Place: "The question", the sentence after (2), and the first line of §2.2.
   Grade: minor.
   Problem: the convention that an arrow fixes the domain **exactly** is stated only for f_i : c → d. The proof in §2.2 needs it for the marks as well, in the form dom f_m = m. The same notation makes this the natural reading, and §1.3 supplies it.
   Repair: say that the convention also applies to f_a : a → a.
   This does not affect the verdict.

The source's own review lists seven possible failures. I agree with how each is met.

## Confidence and what would change it

About 98 percent that the theorem and this proof are correct. The argument is short, each step was rederived, and small cases were enumerated. A table with two tied roots r, t and labels y, z for which (ry)z and (ty)z fall in different classes would break §1.2. A list satisfying (1) in which (9) fails for some label of S would break §2.1. I found neither, and the proofs exclude both.

## What the result depends on

Only the definition of F. It rests on no other result in this repository and on no cited theorem.

This report changes no status. It covers the equivalence of F and PF only. It says nothing about the truth of PF or about its bounds.
