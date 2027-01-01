> **Provenance.** Imported 2026-12-31. Source: branch cardinals/laver-tables-and-wholeness, commit efca023a223b, path jobs/2026-12-25-laver-tables-and-wholeness/reading/DD-recursive-filtering.md in the project's private working repository. Written 2026-12-25 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 1 link remapped. Not peer reviewed.

# Recursive closure for simultaneous filtering

Research note · 25 December 2026

**Result.** The original hugeness construction can produce filters on a well-order which answer every DD challenge on **all positions at once**. Every answer can immediately be used on either side. The exact zeros and ones of the old filtering puzzle survive. For a fixed left filter one can even choose all the answers together so as to carry over prior answers and every equation between compositions.

From one $h$-huge cardinal $\kappa$, there is a single such board on $\kappa$ and a normal-measure-one set $H\subseteq\kappa$ on which **every increasing $(h+2)$-tuple** is a critical orbit through its last listed point. In particular one huge gives all triples, and one 2-huge gives all quadruples, on the respective boards. Each orbit uses one mask. The masks for distinct tuples may differ.

**Limit.** These are infinite boards. The guaranteed number of passes is $h+1$. This gives neither unbounded passes for fixed $h$ nor a weaker upper bound for finite DD. In fact the direct intersection procedure stops shrinking after $h+1$ filters. A computation on finite widths also suggests a reason to be cautious about this particular construction as a route to a separation from LT.

## 1. Changing how we add a row

The earlier [simultaneous filtering construction](../../laver/simultaneous-filtering/filtering-and-flipping.md) selected subsets $X_i$ successively so that a later $X_j$ was closed under the enumeration $e_i$ of $X_i$ and its partial inverse. Hence
$$
             u\in X_j\quad\Longleftrightarrow\quad e_i(u)\in X_j
             \qquad(i<j)
$$
on the domain of $e_i$. This makes a later row reproduce itself when read at the ones of an earlier row.

There is a one-line obstruction to making every new DD answer a later row in that sense. Let $a$ enumerate $A$, and suppose $p=d(a)<a(p)<s$, with $s$ the marker. A self-answer $C$ first deletes $a(p)$, so it contains $p$ and omits $a(p)$. It cannot be closed under $a$.

We use the old selection procedure for **new filters through which to read the whole earlier board**. To answer a challenge we instead lift a filter on the shorter list of surviving positions. At the pointwise image of a huge embedding this lift has a particularly simple form.

## 2. A recursion on the width and the stage of admission

A mask of ordinal width $s$ is a subset $A\subseteq s$. Put $r=\operatorname{otp}(A)$. Use lower-case $a$ for its increasing enumeration on $r$, extended by $a(x)=s$ for $r\le x\le s$. Its first move $d(a)$ is its first omitted ordinal, defaulting to $s$. Products are ordinary compositions of these extended actions. The identity mask is all of $s$. A nonidentity crosses if some finite iterate sends its first move to $s$. In that case $r<s$, since otherwise it would always send visible inputs to visible outputs.

For a shorter mask $B\subseteq r$ a lift $C\subseteq s$ through $A$ has to obey
$$
 c(a(i))=a(b(i))\quad(i\le r),\qquad
 d(c)=a(d(b)).                                                   \tag{1}
$$
Here $b$ has marker $r$, and $a(r)=s$. Require also
$$
                C\cap A=a\, '' B.                                \tag{2}
$$
In words, reading $C$ at the ones of $A$ returns $B$ exactly. Equation (1) determines the values of $c$ at the indices $a(i)$. Equation (2) rules out additional hits on the range of $a$ from other indices. They are different requirements.

We define three versions separately. The families at smaller widths in any definition are those of the same version.

* **Ordinary** requires (1) separately for each $B$.
* **Exact** also requires (2) separately for each $B$.
* **Simultaneous** requires one assignment $B\mapsto L_A(B)$ satisfying both, taking identity to identity and carrying every answer triple in the smaller board to an answer triple in the larger one. Here an exact answer triple at one width satisfies the DD equations and the intersection condition with the right mask restricted to the surviving length. The assignment must preserve all equations between finite compositions, including the empty product.

Write $F_s$ for the chosen version. With $F_t$ already defined for $t<s$, admit the identity at stage zero. A nonidentity $A$ may enter at a subsequent stage if

1. it crosses and $A\cap t\in F_t$ for every $t<s$,
2. for **every** $B\in F_r$, the required lifts at width $s$ are available among masks admitted at strictly earlier stages, with the simultaneous choice in the third version.

Use unions at limits and take the least fixed point. This is a monotone induction on a set. The possible right operands are fixed before the induction at $s$ begins. In particular no operand can disappear as we admit more lifts. Write $\rho_s(A)$ for the first stage of admission.

**Lemma 1.** $F_s$ is a complete DD board on the ordinal width $s$. For every nonidentity left operand, answers can be chosen at strictly lower rank.

Indeed take any $A,D\in F_s$ with $A$ nonidentity. The mask $B=D\cap r$ belongs to $F_r$. Use its lift. At $i<r$ the value $b(i)$ is the value of the action of $D$ clipped at $r$. Clipping does not affect the result after $a$. At $i\ge r$ both composites saturate. The same clipping argument gives the first-move rule. In the exact versions the original mask $D$ is recovered on the first $r$ bits. The identity on the left is immediate.

Thus the recursion really answers a challenge involving two previously produced answers. There is no bound on how many challenges may follow. In the simultaneous version the lift is injective by (2). Composition belongs to each family as well. Rotate $ab$ to $ca$ by (1), then rotate again. As long as the left factor is nonidentity its rank drops, so the product eventually appears as a single member.

**Lemma 2.** A mask belonging at a smaller width can be used unchanged as a set at any larger width, with zeros appended.

At the larger width $s$, prove this in order of the old width $t<s$ and then of admission rank there, using the result at smaller target widths. Prefixes are legal by induction. For the old identity the padded mask is the cut $P_t$ fixing below $t$ and saturating from $t$ on. Its lifts are the padded nonidentities from width $t$, with identity sent to identity. To avoid any apparent circularity, first pad all the old nonidentities, then add $P_t$. For an old nonidentity the shorter width $r$ stays the same. Pad its earlier nonidentity lifts and use the new identity for the identity lift. This still gives (1) and (2). It preserves the extra simultaneous requirements because a nonempty product involving a nonidentity is nonidentity and acts by the padded old product. In particular padding with identity sent to identity preserves answer triples, including cases with an identity answer. All padded nonidentities still cross.

## 3. The huge embedding supplies the lifts

Assume $j:V\to M$ witnesses $h$-hugeness, $h\ge1$, with
$$
       \kappa=\kappa_0,\qquad \kappa_{i+1}=j(\kappa_i),\qquad
       \lambda=\kappa_h,\qquad {}^\lambda M\subseteq M .
$$
Use the usual transitive ultrapower. The critical sequence entries $\kappa_0,\ldots,\kappa_h$ are strongly inaccessible. For the closure and rank calculation see [Hu, Proposition 14.2](https://hexagonmath.org/pdf/2612.03816v1#page=40). The background to the original reflection argument is [Bagaria and Lücke, §9](https://www.math.uni-hamburg.de/personen/luecke/publications/HugeRefl_correction.pdf).

Take $s=\lambda+1$, retaining the last cardinal as a position. The extra point will supply the last pass. We give the proof for the simultaneous version. Dropping the extra requirements throughout the proof gives the other two versions.

**Absoluteness through $s$.** The two universes have the same subsets of every $t\le s$. For every $u<\lambda$, $|F_u|\le 2^{|u|}\le\lambda$. The nonidentity members of $F_\lambda$ have order type below $\lambda$, hence are bounded by regularity. Thus $|F_\lambda|\le\lambda$ by the strong limit property, and $|F_s|\le\lambda$ by clipping off the last bit. These counts apply internally as well.

Induct on width through $s$, and within each width on the stages of admission. All individual masks are common to the two calculations. Every candidate simultaneous lift assignment from a smaller family can be coded by at most $\lambda$ pairs of common elements, so it belongs to $M$ by closure. The conditions on it concern functions, masks and finite lists common to the two universes. Thus the calculations agree at successors and at limits. This does not assume that $M$ contains every collection of subsets of $\lambda$.

**Theorem 3.** In $M$, the set $X^*=j\,''s$ belongs to $F_{j(s)}^M$. Every prefix of this filter belongs at its own width.

Let $\beta\le j(s)$ and $X_\beta=X^*\cap\beta$. Its order type $r$ is at most $s$ and its enumeration is $i\mapsto j(i)$ for $i<r$. Induct on $\beta$. An identity prefix needs no argument. Every other prefix starts at $\kappa$, and crosses because the full orbit reaches $j(\lambda)$ and then the marker. All its proper prefixes have already been handled.

For $B\in F_r^M=F_r^V$ put
$$
                    \boxed{L_{X_\beta}(B)=j(B)\cap\beta.}          \tag{3}
$$
We have $\beta\le j(r)$, since $j(r)$ is the next omitted enumeration value if $r<s$, and otherwise $j(r)=j(s)$. By elementarity $j(B)\in F_{j(r)}^M$, so (3) is a member at width $\beta$ by prefix closure. For each $i<r$,
$$
 j(i)\in j(B)\quad\Longleftrightarrow\quad i\in B,\qquad
 j(b)(j(i))=j(b(i)).
$$
This proves (1) and (2) after clipping, including the case $b(i)=r$. The first deleted point is transported the same way. All prior exact answers and composition equations are preserved by $j$ and by clipping, since the maps are extensive. The assignment itself is in $M$ by the cardinality calculation and closure.

There is a subtlety about ranks. Membership of the proposed outputs in the final $F_\beta^M$ suffices. Take a stage past all their admission stages. At that stage the rule admits $X_\beta$ if it has not already entered. The particular lifts (3) need not precede the **least** stage of $X_\beta$. The definition ensures the existence of some earlier lifts at its least stage. This proves the theorem.

**Reflection to the original width.** Use the measure on subsets of $s$ derived from the seed $X^*$. A property holds almost everywhere when its image holds of the seed. Consequently almost every filter $X$ is a member of $F_s$ and has
$$
 X\cap\kappa=\delta<\kappa,\quad
 \kappa_0,\ldots,\kappa_h\in X,\quad
 \operatorname{otp}(X\cap\kappa_i)=\kappa_{i-1}\quad(1\le i\le h).
$$
Here $\delta$ is strongly inaccessible and can be required to exceed any prescribed bound below $\kappa$. Reading off the increasing enumeration yields the orbit
$$
               \delta\mapsto\kappa_0\mapsto\kappa_1\mapsto
                       \cdots\mapsto\kappa_h.                      \tag{4}
$$
Thus the same fixed ordinal board supplies $h+1$ visible passes. If the first move must be the least position, keep actions fixing below $\delta$ and restrict them to the tail. They remain closed by the first-move rule.

## 4. Adding a filter after recursive closure

Choose $X_0$ as in (4), with first move $\delta_0$. Close it under answers in $F_s$, adding one answer per pair at each of countably many stages, and include the identity. Call this countable complete board $D$. We can keep exact answers. More generally we can prescribe a board of cardinality less than $\kappa$.

**Proposition 4.** Almost every new $X$ can be chosen so that all of $D$ lies in the image of one simultaneous lift through $X$. The preimages form a complete board at the shorter width. We may at the same time impose the original closure under specified earlier enumerations and their partial inverses.

In $M$ the old board becomes $j(D)=j\,''D$, since $|D|<\kappa$. Equation (3) at the full width contains every one of these members in its image. The lifts reflect equations by evaluating at $j(i)$ for the old inputs, and reflect the membership tests by (2). In particular the old answer triples have preimages that are answer triples. These facts reflect together. Closure under fewer than $\kappa$ old partial maps follows in the same way, since evaluation of an image map on pointwise images stays in the pointwise image whenever defined.

We next arrange that the old board survives **every intersection** in a finite sequence. For $Y\subseteq s$ let $e_Y$ enumerate $Y$, and write
$$
        A\downarrow Y=\{i<\operatorname{otp}(Y):e_Y(i)\in A\}.
$$
By a successful projection on $Y$ we mean that these masks are in $F_{\operatorname{otp}(Y)}$, their enumerations reproduce the restricted actions by (1) with $Y$ as the left filter, and the answer triples of $D$ project to answer triples. Include the old visible first moves, the points in (4), and a distinguishing input for each two different old actions in $Y$. The marker in the projection corresponds to the original marker. This makes the projection injective on $D$.

Suppose $Y$ already gives a successful projection. For almost every new $X$, $Y\cap X$ also does. In $M$,
$$
                      j(Y)\cap X^*=j\,''Y.
$$
After enumeration, the projected masks of $j(D)$ there are literally the old $A\downarrow Y$. Membership in the appropriate $F$ is absolute by §3. The action and answer tests follow by evaluating on image points. The required individual points are in the seed. Reflect back. Start with $Y=s$, and at each stage impose this condition for every intersection so far, together with the earlier closure conditions. This proof avoids presuming that an arbitrary restriction of a good mask to a good filter is good.

## 5. The orbit after repeated compression

Pick $X_1,\ldots,X_m$ as above, with $\delta_0<\delta_1<\cdots<\delta_m$ and all later filters closed under the earlier enumerations and partial inverses. Set $Y_t=\bigcap_{i=1}^t X_i$, with $Y_0=s$.

**Theorem 5.** For $0\le t\le h+1$ the orbit of the projected starter is
$$
  \delta_0,\ldots,\delta_t,\kappa_0,\ldots,\kappa_{h-t},             \tag{5}
$$
where the cardinal tail is empty for $t=h+1$. The projected width is the last listed ordinal plus one. For $t\ge h+1$ the **sets** $Y_t$ are constant, as long as the construction continues with the stated closure and increasing cuts.

To calculate an intersection, pull it back through its earliest filter. The old simultaneous filtering equivalence gives
$$
 X_i\cap\cdots\cap X_t
 = e_i\,''\big((X_{i+1}\cap\cdots\cap X_t)\cap(\kappa_{h-1}+1)\big)
 \quad (i<t).
$$
After each pullback the current top $\kappa_j$ goes to $\kappa_{j-1}$ for $j\ge1$, while $\kappa_0$ goes to $\delta_i$ under the $i$th pullback. Already exposed $\delta_0,\ldots,\delta_{i-1}$ are fixed. This proves (5) and the width claim since the original last point belongs to every filter. After $h$ pullbacks only the portion through $\kappa_0$ is read. The next filter there is precisely $\delta_{h+1}\cup\{\kappa_0\}$. Every subsequent filter contains this set. Pushing back by the same enumerations proves equality of the actual intersections.

There is little freedom to undo this by reordering. If $X_j$ contains $\kappa_0$ and is closed under the partial inverse of $e_i$, then it contains $e_i^{-1}(\kappa_0)=\delta_i$, forcing $\delta_i<\delta_j$ for these profiles. Even if we drop the inverse condition, any nonempty collection of these filters containing the original first move $\delta_0$ has intersection containing the entire initial segment below the least of their cuts. If those cuts are inaccessible, the part of that segment starting at $\delta_0$ is still infinite. This argument concerns retaining the whole intersection. It leaves open pruning it to selected points.

These statements also hold for a subsequence, with the indices changed accordingly. In particular late rows can be added after any finite amount of earlier work, but taking more intersections along this increasing sequence cannot reach a finite order. Even the interval from $\delta_0$ through $\delta_{h+1}$ is infinite.

**Corollary 6.** There is one normal-measure-one $H\subseteq\kappa$ such that for every increasing $(h+2)$-tuple from $H$, a mask of the single board $F_\kappa$ has exactly that visible critical orbit.

Let $U$ denote the derived measure on filters. Its projection by $X\mapsto X\cap\kappa$ on the measure-one domain where this is an ordinal is the normal measure $W$ derived at $\kappa$, since $X^*\cap j(\kappa)=\kappa$. For $U$-almost every first choice, then $U$-almost every second choice, and so on through $h+2$ choices, the construction succeeds. The countable board chosen after the first choice may depend on that choice. The conclusion that the tuple of cuts is an orbit at its last member plus one depends only on the cuts. By (5) it therefore holds for the corresponding iterated $W$ quantifiers.

For completeness, turn those quantifiers into one set by induction on tuple length. For $W$-almost every first entry $x$, induction gives a set $H_x\in W$ all of whose increasing tails work for $x$. Intersect the set of good first entries with the diagonal intersection of the $H_x$, taking the whole space at other indices. Normality gives a set in $W$ and all its increasing tuples work. Finally apply Lemma 2 to pad each resulting mask by zeros to width $\kappa$. This places them in the same $F_\kappa$ without adding any more visible orbit entries.

**Why concatenation is still an issue.** For example, the triple conclusion can give masks realizing $x,y,z$ and $y,z,w$ on the same board. The first of these masks can stop at $z$. A lift through a filter transports a prescribed orbit pointwise and can clip its tail. It does not append $w$ to the first mask's orbit. Also, if one just composes the two particular padded masks in either order, the resulting action dominates each factor pointwise and cannot survive longer from $x$ than the first. A proof of unbounded passes at fixed $h$ needs a further idea.

## 6. What the recursion does at finite widths

The fast calculation treats the ordinary and exact versions. The last check tests the simultaneous requirement independently at smaller widths.

Let $F_n$ be the family just below a proposed new position $n$. Set
$$
             R_n=\{p\in F_n:p\cup\{n\}\in F_{n+1}\}.
$$
By clipping and padding, $F_{n+1}$ consists of the old masks and the masks obtained by adding the new position to members of $R_n$. We identify each prefix $p$ with its increasing list. The full prefix of length $n$ is in $R_n$ because it gives the identity.

For any other $p$ put $r=|p|<n$. Test each $q\in R_r$ except the full prefix. Put $l=|q|$. We need some already admitted prefix $v\in R_n$ satisfying
$$
 |v|=p(l),\quad d(v)=p(d(q)),\quad
 v(p(i))=p(q(i))\quad(i<l).                                       \tag{6}
$$
In this display use $d(q)=l$ when $q$ consists of the first $l$ ordinals, and likewise for $v$. The exact version adds $|p\cap v|=l$. Start with no proper prefixes and iterate the admission rule to the least fixed point.

To verify this, the left and right masks are $p\cup\{n\}$ and $q\cup\{r\}$ on widths $n+1$ and $r+1$ respectively. The last prescribed output of the answer is $n$ at input $p(l)$, which forces its entire length and hence (6). The specified hits account for $l$ common points below $n$, so the extra count checks the absence of any other hits. If a shorter challenger omits $r$, it is a mask on width $r$. Use the old answer through $p$ at width $n$, padded with zeros. If the shorter challenger is the identity of width $r$ this means using the cut $P_n$. This proves sufficiency. Conversely, the new top-containing challenges necessarily have earlier top-containing answers, which proves necessity by induction on admission stage.

One can skip initial segments $q$ in this computation. All proper initial segments of $n$ belong to $R_n$. To see this, for an initial segment of length $r<n$ the required $v$ in (6) is $q$ itself. For $q\in R_r$ proper this follows by monotonicity of the extension sets under increasing the last position, or directly as follows. Every proper $p\in R_{n-1}$ reenters $R_n$ by the same formation proof, in the same order, since the tests and (6) are unchanged. The full prefix of $n-1$ can then enter, since all its proper challengers are among those just reentered. Induction starting at $R_0$ proves the assertion. Thus for an initial-segment challenger one can always use the initial segment of length $p(l)$. Preloading these known members changes the stage numbers but does not change the least fixed point.

### Comparison with Laver tables

For comparison use the set of distinct masks of the classical table of size $2^n$. The mask for row $a$ lists $v_2(a*2^i)$ when less than $n$, with vanishing products clipped at $n$. Equivalently its ones mark the levels where the period doubles. See [Hu, §3.1](https://hexagonmath.org/pdf/2612.03816v1#page=7). The code uses the ordinary row recursion independently of (6).

| Width | Ordinary masks | Exact masks | Distinct classical masks |
|---:|---:|---:|---:|
| 5 | 26 | 26 | 26 |
| 9 | 141 | 141 | 141 |
| 12 | 360 | 360 | 360 |
| 16 | 1,004 | 1,004 | 1,004 |
| 20 | 2,426 | 2,426 | 2,426 |
| 24 | 5,144 | 5,144 | 5,144 |
| 32 | 18,146 | 18,146 | Unchecked |

All three **sets** agree at every width through 24. The ordinary and exact sets agree through 32. A separate search through width 12 gives the very same sets even in the simultaneous version. This checks existence of some exact answer. It does not say that a particular Laver product always gives one, nor does it settle the old conjecture about equality of filtering records for that product.

There is a theoretical check on one direction. At the first width where the ordinary family and the classical set differ, there can only be **additional ordinary masks**. Indeed assume equality below $n$. A classical mask from a nonzero residue $a$ has length $r<n$ and passes all prefix tests. The shorter challengers at width $r$ are classical by hypothesis. Represent any nonidentity challenger by a residue $b$ strictly between 0 and $2^r$, and use the same integer in the larger table. Its projected mask is the prescribed one. Then $a*b$ is a strictly larger residue than $a$ because $2^r$ is the period and the row is increasing before its first zero. Its mask answers by the classical transport identities. Descending induction on $a$ gives earlier admission of all the required answers. The identity challenger uses the identity. Classical nonidentity masks cross on a finite order. This proves inclusion at the first possible discrepancy.

Consequently the unrestricted choice of a DD answer and the requirement to lift **all** smaller masks pull in different directions. A strict separation may well need a more selective family of shorter challengers. Equality at all widths is open in this note. The finite evidence alone gives no arithmetic equivalence.

## 7. What remains

The immediate recursive closure problem for the huge filters has an affirmative answer on ordinals. The simultaneous version retains earlier answers as well as the exact bits. This addresses an obstruction that arises when one tries to add each output as a fresh later row.

The unresolved issue for a weaker upper bound on DD is to get a **finite** complete board for arbitrarily many passes from one fixed hypothesis. The next useful distinction is between every available smaller challenger and only the challengers in the generated board. For the latter it would suffice to preserve a finite set of positions containing the starter orbit and the first moves of selected answers, closed under the actions of those answers up to the marker. The restriction then respects composition and first moves. Requiring the entire intersection of a sequence of filters to become that finite set fails by Theorem 5.

## Appendix A. Reproducing the ordinary and exact comparisons

Save this block as `check.cpp`. Compile with `g++ -std=c++17 -O3 check.cpp -o check`. Running `./check` compares through width 18. Running `./check 32 24` gives the full comparison reported here and uses several gigabytes of memory during the classical calculation. Keep assertions enabled. At widths through 10 the program also constructs both families directly from §2, without the shortcut (6).

The row code writes a nonidentity residue as $2^n-x$. It stores one period, using the fact that each positive entry of the row is larger than its label, so earlier stored rows suffice. The low bit of the absolute value of a negative representative is the same as that of its residue. In computing $R_t$, each unsatisfied condition watches the list of its possible witnesses. The condition is discharged when the first such witness enters. All tests compare sets of masks.

```cpp
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <string>
using namespace std;
using U=uint64_t;
int cnt(U m){return __builtin_popcountll(m);}
int first(U m){return __builtin_ctzll(~m);}
constexpr int W=33;
struct mask{
 U m;
 int n,d;
 int vals[W];
 mask(U v):m(v),n(cnt(v)),d(first(v)){
   for(int i=0;v;v&=v-1) vals[i++]=__builtin_ctzll(v);
 }
 int operator()(int i)const{assert(i>=0&&i<n);return vals[i];}
};
struct Board {
vector<mask> F[W],R[W]; // R[t] all prefixes that can receive new last point t
// Given prefixes p, q, v decide whether v is a good answer after adding last.
bool exact;
explicit Board(bool e):exact(e){F[0].emplace_back(0);}
bool matches(const mask &p,const mask &q,const mask &v){
 if(exact && cnt(p.m & v.m)!=q.n)return false;
 for(int i=q.n-1;i>=q.d;--i)if(v(p(i))!=p(q(i)))return false;
 return true;
}
void grow(int t){
 // width t+1; all prefixes for testing are already in F[t].
 int z=F[t].size()-1;
 vector<vector<int>> watch(z);
 vector<int> need(z);
 vector<char> done(z);
 vector<int> ready;
 vector<int> group[W][W]; // length, first deleted
 for(int i=0;i<z;++i){
   auto &v=F[t][i];group[v.n][v.d].push_back(i);
 }
 // For each demand connect it to each possible witness. No identity
 // witness is needed. We skip q which is an initial segment, since
 // its answer prefix is always an initial segment (proved inductively).
 vector<int> owner;
 for(int i=0;i<z;++i){
    auto &p=F[t][i];
    int base=owner.size();bool possible=true;
    for(auto &q:R[p.n]){
      if(q.d==q.n) continue;
      int dem=owner.size(); bool found=false;
      for(int j:group[p(q.n)][p(q.d)])if(i!=j && matches(p,q,F[t][j])){
           watch[j].push_back(dem);found=true;
      }
      owner.push_back(i);
      if(!found){possible=false;break;}
    }
    need[i]=owner.size()-base;
    if(possible&&!need[i])ready.push_back(i);
 }
 
 for(size_t l=0;l<ready.size();){
    size_t h=ready.size();
    while(l<h){
       int i=ready[l++];done[i]=1;
       for(int d:watch[i])if(owner[d]>=0){
          int w=owner[d];owner[d]=-1;
          if(!--need[w])ready.push_back(w);
       }
    }
 }
 F[t+1]=F[t];
 for(int i=0;i<=z;i++)if(i==z||done[i]){
     auto &m=F[t][i];R[t].push_back(m);F[t+1].emplace_back(m.m|(U(1)<<t));
 }

}
// Negative row number x = 2^n - a. Every product value in this notation
// has absolute value below x. Compute only the first period of each row.
void compareLaver(int n){
 using T=uint32_t;
 T z=T(1)<<n;
 vector<T> base(z),period(z),all;
 all.reserve(size_t(z)*48);
 vector<char> hit(z);hit[z-1]=1;
 for(T x=1;x<z;x++){
   T v=x-1;U m=0;
   base[x]=all.size();
   for(T i=1;;i++){
     all.push_back(v);
     if(!v){period[x]=i;break;}
     if((i&(i-1))==0) m|=v&-v;
     v=all[base[v]+((-x)&(period[v]-1))];
   }
   hit[m]=1;
 }
 int extra=0,miss=0;
 for(auto &a:F[n]){
   if(!hit[a.m])extra++;
   hit[a.m]=0;
 }
 for(T i=0;i<z;i++)if(hit[i])miss++;
 if(extra||miss)throw runtime_error("Classical set mismatch");
}

// Independent direct test. Start from all masks with legal prefixes.
// Inspect every smaller mask, even if it omits its own last position.
void direct(int n){
 U top=(U(1)<<n)-1;
 vector<U> old={top}, pending;
 for(auto &q:F[n-1])for(U v:{q.m,q.m|(U(1)<<(n-1))})
     if(v!=top)pending.push_back(v);
 while(true){
    vector<U> remaining,add;
    for(U x:pending){
       mask a(x);
       bool ok=true;
       for(auto &b:F[a.n]){
          int d=b.d<a.n?a(b.d):n;
          bool found=false;
          for(U z:old){
             if(first(z)!=d)continue;
             if(exact && cnt(z&x)!=b.n)continue;
             mask c(z);bool good=true;
             for(int i=0;i<a.n;++i)
               if((a(i)<c.n?c(a(i)):n)!=(i<b.n?a(b(i)):n)){
                  good=false;break;
               }
             if(good){found=true;break;}
          }
          if(!found){ok=false;break;}
       }
       (ok?add:remaining).push_back(x);
    }
    if(add.empty())break;
    old.insert(old.end(),add.begin(),add.end());pending.swap(remaining);
 }
 sort(old.begin(),old.end());
 assert(old.size()==F[n].size());
 for(size_t i=0;i<old.size();++i)assert(old[i]==F[n][i].m);
}
};
int main(int argc,char **argv){
 int n=argc>1?stoi(argv[1]):18,check=argc>2?stoi(argv[2]):18;
 if(n<1||n>32||check<0||check>24)return 2;
 Board basic(false),both(true);
 for(int t=1;t<=n;t++){
   basic.grow(t-1);both.grow(t-1);
   auto &x=basic.F[t],&y=both.F[t];
   assert(x.size()==y.size());
   for(size_t i=0;i<x.size();i++)assert(x[i].m==y[i].m);
   cout<<"width "<<t<<" masks "<<x.size();
   if(t<=10){basic.direct(t);both.direct(t);cout<<" direct-ok";}
   if(t<=check){basic.compareLaver(t);cout<<" classical-ok";}
   cout<<endl;
 }
}
```

## Appendix B. Independent search for simultaneous lifts

The following Python 3 code searches for the simultaneous version directly. The domain of a proposed assignment is a complete smaller monoid. Assigning one image propagates every forced product with already assigned images. When $(y,z)$ belongs to the relation computed below, $z$ is an exact answer for some challenge with left side $y$. The product equation is preserved by the homomorphism and first moves are preserved by (1). Hence for the two chosen images $j,k$ the remaining condition is precisely that their intersection be the product $kj$. A full assignment proves that all these requirements can be met together.

The variable `old` is preloaded with padded masks as justified by Lemma 2. Treating already known members as present changes no final membership in a least fixed point. The last lines compare with a separate direct implementation of the classical row recursion.

```python
def product(a,b):
    m=0
    while a and b:
        if b&1:m|=a&-a
        a&=a-1
        b>>=1
    return m
def pos(a,n):
    return [i for i in range(n) if a>>i&1]+[n]
def d(a):
    return (a+1 & -(a+1)).bit_length()-1
def relations(A,n):
    # The multiplication table and pairs (y,z) for which z is
    # an exact answer with y on the left for some right operand.
    mul={(x,y):product(x,y) for x in A for y in A}
    assert set(mul.values())<=A
    req=set()
    for y in A:
        p=pos(y,n)
        lookup={(mul[y,b],p[min(d(b),len(p)-1)]) for b in A}
        for z in A:
            if mul[z,y]==z&y and (z&y,d(z)) in lookup:req.add((y,z))
    return mul,req
def works(A,mul,req,opt):
    if not all(opt.values()):return False
    def extend(v,x,c):
        todo=[(x,c)]
        while todo:
            y,j=todo.pop()
            if y in v:
                if v[y]!=j:return False
                continue
            if j not in opt[y]:return False
            v[y]=j
            for z,k in v.items():
                f,g=product(j,k),product(k,j)
                if (y,z) in req and g!=j&k:return False
                if (z,y) in req and f!=j&k:return False
                todo.extend([(mul[y,z],f),(mul[z,y],g)])
        return True
    def solve(v):
        if len(v)==len(A):return True
        y=min(A-v.keys(),key=lambda z:len(opt[z]))
        for j in opt[y]:
            w=v.copy()
            if extend(w,y,j) and solve(w):return True
        return False
    return solve({})
def run(N):
    F=[{0}]; classes=[]
    for n in range(1,N+1):
        classes.append(relations(F[-1],n-1))
        top=(1<<n)-1
        pool=F[-1].copy()
        todo={x|(1<<(n-1)) for x in pool}-{top}
        old=pool|{top}
        candidates={}
        for a in todo:
            p=pos(a,n);r=len(p)-1
            slots={b:set() for b in F[r]}
            for b in F[r]:
                right=product(a,b)
                for c in old|todo:
                    if d(c)==p[d(b)] and product(c,a)==right and c&a==right:
                        slots[b].add(c)
            candidates[a]=slots
        while True:
            ok=set()
            for a in todo:
                r=a.bit_count()
                opt={b:S&old for b,S in candidates[a].items()}
                if works(F[r],*classes[r],opt):ok.add(a)
            if not ok:break
            old|=ok;todo-=ok
        F.append(old)
        print(n,len(old),flush=True)
    return F

def classical(n):
    size=1<<n
    rows={0:list(range(1,size))+[0]}
    for a in range(size-1,0,-1):
        row=[(a+1)%size]
        while row[-1]:
            previous=rows[row[-1]]
            row.append(previous[a%len(previous)])
        rows[a]=row
    result=set()
    for row in rows.values():
        m=0
        for i in range(n):
            x=row[((1<<i)-1)%len(row)]
            m|=x&-x
        result.add(m)
    return result

if __name__=='__main__':
    F=run(12)
    for n in range(1,13):
        assert F[n]==classical(n)
```

