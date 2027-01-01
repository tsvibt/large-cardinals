> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-2/full-domain.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 2 links remapped. Not peer reviewed.

# Why the five-mark construction uses a restricted domain

[Five marks by a one-row change](README.md) · [Independent checker](verify-five.cpp) · 26 December 2026

The new row on the generated subalgebra is a homomorphism on the smaller inputs it actually sees. Requiring the corresponding homomorphism to work on a whole smaller classical table puts a sharp limit on the available choices. This note proves that limit and describes what happens to an unrestricted finite version of the trees used in the [huge upper bound][upper].

## One row

Write $A_n$ for the Laver table of size $2^n$, with 0 denoting the identity. Use its usual ordering of residues for arithmetic. Let $p_n(a)$ be the least positive column where row $a$ returns 0. A homomorphism here preserves 0.

**Lemma.** Every homomorphism $f:A_r\to A_n$ is a classical row read on the first $2^r$ columns, with the last column identified with 0. In fact that row has index $a=f(1)-1$ modulo $2^n$. Its period divides $2^r$, with equality precisely for injective $f$. At $r=0$ read 1 as 0.

Indeed, start at $y=f(1)$ and repeatedly multiply on the right by $y$. By the homomorphism law this lists $f(1),f(2),\ldots,f(2^r)$. It also lists $a*1,a*2,\ldots,a*2^r$ by left distributivity, since $a*1=y$. A period is injective and the final value is 0. This gives all assertions. Conversely any such row factors through reduction modulo $2^r$ and is a homomorphism by distributivity. These classical table facts are also explained in [Hu, Lemma 3.1 and §3.1][hu].

The example in the main note modifies row 12 of $A_{17}$. For the 28 residues seen at width five it realizes the level map
$$
0,1,2,3,4\longmapsto 0,1,4,5,16.
$$
An extension to all of $A_5$ preserving this map would have an image for the missing generator 1. By the lemma this would produce a classical row with first move $2\to4$ and next move $4\to16$. There is no such row in $A_{17}$, as the checker below verifies. In particular **no alternative choice of an image of 1 repairs the homomorphism** while retaining this action. Replacing the small domain by a larger one can lose exactly the freedom we need.

## A finite hierarchy with the full domain at every node

Here is a more general version. Take the distributive tree construction of [the earlier note, §2][trees] at finite widths. For now omit its extra exact-intersection and canonical-cut tests at **every** width. Allow the original crossing condition, with no three-step bound. This convention matters because changing the set of accepted trees also changes the domains at larger widths.

At width $n$ there is an identity $e$. Each other label $x$ has a strictly increasing list $a$ of $r<n$ visible entries in $[0,n)$, saturated at $n$ thereafter. Its children are indexed by the entire algebra at width $r$. Its product with $b$ is the child indexed by $b|r$. Require the map $L$ from indices to children to preserve products and the identity. For a child $L(i)$ we require
$$
L(i)\circ a=a\circ i,\qquad d(L(i))=a(d(i)),
$$
using the visible actions, with $d$ the first move. Restriction to $t<n$ clips each list at $t$. With $q$ entries remaining, the rule on that prefix must factor through restriction to $q$ and send $i|q$ to $L(i)|t$. An identity prefix uses the identity rule. Trees are well founded and equality is equality of the data, with no extra names.

**Claim.** This construction yields exactly $A_n$ for every finite $n$, with restrictions given by reduction and masks given by the usual valuation actions. The claim has two steps.

### All classical rows are present

Induct on $n$, starting with $A_0$. In $A_n$ use the action $a(i)=v_2(x*2^i)$, with valuation of 0 set to $n$. The length $r$ is $\log_2 p_n(x)$. A nonidentity row has $r<n$. Each row increases strictly until saturation and first moves at $v_2(x)$, so its first move eventually crosses. See [Hu, §3.1][hu]. Give the nonidentity row $x$ child $x*i$ for $i\in A_r$. The representative of $i$ is immaterial by periodicity. Build these trees backwards from the last row, as every nonzero output of a proper row has strictly larger numerical index. The zero output is the leaf $e$.

Reduction to $A_t$ projects the valuation list by clipping. The number $q$ of entries surviving is the logarithm of the projected period, so projection of the child depends only on $i$ modulo $2^q$. For a nonidentity prefix these are the children of the corresponding smaller tree, by the two inductions. An identity prefix has the identity rule. Consequently the product computed on trees is the classical product. The child rule is a homomorphism by left distributivity and periodicity, and the two action equations follow from distributivity and the valuation law. Distinct rows give distinct trees since their actions on the generator give distinct successors, or directly by following the child at the index of 1 repeatedly until reaching $e$.

### There is no room for an extra tree

At width $n$, induct on tree rank. Let a proper root have length $r<n$. Its children are classical by the induction on rank, and its indexing algebra is $A_r$ by the induction on width. Its child map $L:A_r\to A_n$ takes only 0 to 0, since every other input has first move below $r$ and hence a child of first move below $n$. The one-row lemma now identifies $L$ with a classical row of period exactly $2^r$. The only way to have a smaller period would be to reach 0 prematurely.

The visible list is forced too. For $i<r$ its entry $a(i)$ equals $d(L(2^i))$. Thus both the list and the whole child map are those of the classical row just identified. This closes both inductions.

### Scope of the result

The original tree construction also requires exact intersection of masks and a canonical rule at cuts. The [checker](verify-five.cpp) checks these two extra conditions for every classical row at every width through 17. For a row with mask $a$ of length $r$, it tests each input $b<2^r$ and checks
$$
\operatorname{im}(x*b)\cap\operatorname{im}(x)
= a\,''\big(\operatorname{im}(b)\cap[0,r)\big)
$$
on visible levels. For an initial cut the child at nonzero index $b$ must also be the padded earlier label $2^n-2^r+b$. Indeed this is the classical padding: at each extra width the representative in the upper half has the same period and only positive outputs in the upper half, and thus gives the old tree. This follows by projection, since the final lift of a zero result to the halfway point would violate strict increase above the row index.

These finite checks and the same two inductions identify the original distributive construction through width 17. No assertion about those two extra tests at larger widths is needed here. Likewise the result does not concern the transfinite construction, in which one takes a finitely generated subalgebra before renumbering its levels. It places no upper bound on what can be done on restricted domains.

## Reproducibility

Run the independent C++17 checker with assertions enabled. The OpenMP option is optional. The program builds classical rows in reverse order, recovers the new rule from its two generator images, and starts with a **fresh** element for that rule. It verifies that old 12 is absent, so the fresh element can be renamed 12. It checks closure, 18 levels including the top, both identity laws, all comparisons, all ten triples of marked levels and all 25,205,301,568 instances of left distributivity.

```sh
g++ -std=c++17 -O3 -fopenmp verify-five.cpp -o verify-five
OMP_NUM_THREADS=4 ./verify-five
```

[upper]: ../2026-12-26-fixed-huge-candidates/README.md
[trees]: ../../../delayed-deletion/upper-bound-attempts/DD-generated-filters.md
[hu]: https://hexagonmath.org/pdf/2612.03816v1
