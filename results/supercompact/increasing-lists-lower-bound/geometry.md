> **Provenance.** Imported 2026-12-31. Source: branch cardinals/deletion-supercompact, commit 4cc61ff2e11b, path jobs/2026-12-31-deletion-supercompact/geometry.md in the project's private working repository. Written 2026-12-31 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 4 links remapped. Not peer reviewed.

# Making a jump endpoint an upper cut

31 December 2026 · Paper argument

This supplies the array interface in [maps.md, §5](maps.md) and [cover.md](cover.md). Use the notation of the [array][A], [sets][S] and [embeddings][E] papers. A position $r$ witness maps the first $r$ entries of its source to the corresponding target entries and ends strictly below target entry $r$. A full witness maps entries $0,\ldots,H$ and can end above the target. All domains have strict slack over the column preceding the target. Write $X_h=X[H]$. Products are copied jumps, juxtaposition of maps means composition with rightmost first, and $L\cdot g$ copies $g$ successively under the word $L$.

## 1. Supply

In [D][D] use all good rows as jumps and name each by its endpoint. The proper-input calculation there gives every required product and square, fixation, and left distributivity on labels. In particular a real auxiliary jump is determined by its endpoint. Use the marked chain found by following witnesses with maximum index and skipping every second term. Prepend the least point $0$ as first mark if necessary. No pruning is required. In each working interval we need only a jump of each prescribed smaller critical point at the first mark ending strictly below the next.

Keep the base $B$ of [A] fixed throughout. Use the extra slots and auxiliary jump sort of [E, §§1–3][E]. A positive violation of injectivity of real endpoints is a literal clash. In statements about real jumps we always exclude the dummy.

## 2. A modified comparison

Take a main array with past columns including $S<R$, followed by ordinary columns including $C<T<U<V$. Other columns can intervene. Write $m=c_S$, $n=c_R$. As usual $c_T$ is the minimum of the domain endpoints of the incoming witnesses at construction, including full witnesses. Thus
$$
 C_h<c_T<T[0],\qquad c_T\le A(f)
$$
for every retained incoming witness $f$ to $T$. These inequalities persist under thinning and common allowed transport.

Choose $q$ strictly above the ranks of all signs to be carried at $T$, including the exactness signs. Use $H\ge q+1$ and put
$$
 F=f(S,T,q),\quad D_0=f(T,U,q),\quad
 J=f(S,U,q+1),\quad I=(J*F)D_0.
$$
Reserve a jump $K$ with
$$
 c(K)=J(c_T),\qquad A(K)>U_h,\qquad B(K)<V[0].
$$
This drops the critical point of the last jump from $J(T[0])$ to $J(c_T)$. Set
$$
 X=KJC=JC,\qquad Y=KJT,\qquad b=B(J).
$$

* $A(J)>T_h$, so $J$ acts through $T$. All the images are at most $b<U_h$. The square gives $I(T[i])=J(T[i])$ for $i<q$. Thus $KI,KJ$ agree at the required query prefix. Only $KJ$ is needed on the whole column.
* $D_0$ fixes $C$ and the copied critical point $Jm$ is above $A(J)$. Thus $I$ fixes $C$. Since $C_h<J(C_h)<J(c_T)$, $K$ fixes both $C$ and $JC$. These fixations include the actions on all jumps ending strictly below the fixed support bounds. In particular
$$
 KI(n)=n,\qquad KJ(n)=Jn,\qquad m<n<Jm<Jn<X[0].
$$
* $X_h=J(C_h)<b$. Since $J(T[0])\ge c(K)$ we have $Y[0]>A(K)>b$. Most importantly, for every incoming witness to $T$ we have
$$
                    KJ(A(f))>A(K)>b.
$$
The last fact would generally fail with the original critical point of $K$.

## 3. Continuing the new array

In the native construction retain the full witnesses into $C$ and $T$ in addition to position witnesses. Their endpoints are below the next main working domain, in particular below $A(J)$ for the witnesses used here. Transport the subarray $B,C,T$ by $KJ$, keeping the incoming full witnesses. This gives $B,X,Y$. It has the old coherence on enlarged supports, with $c_X=J(c_C)$. For $Y$ choose
$$
                             c_Y=b.
$$
This point is strictly above $X_h$, strictly below $Y[0]$, and below every incoming domain at $Y$. These three facts suffice in place of taking the minimum in [A, §2][A].

Take a fresh working domain above all data including $B(K)$, and a jump $P$ there with critical point $b$. It fixes $B,X$ and their supports. Start the next column with $P(Y)$. Its full witnesses before editing are $P$ and $P*f$ for the incoming full witnesses $f$ to $Y$ from $B,X$. The latter have domains $P(A(f))>A(P)$, giving strict slack. The composition identity on points and jumps below the source start follows from the square and distributivity, since $P$ fixes that prefix. Save the position witnesses and edit the column exactly as in [A, §2][A]. Call the resulting column $Z$. In particular $P$ itself is the position-one witness, and all position witnesses $Y\to Z$ agree with $P$ on the enlarged prefix through $Y[0]$. Append as many ordinary columns as required, using the usual minimum from now on. Include the original reserves of [S, §1][S] in this continuation, also at $Y$ if required.

The full witnesses are needed only when constructing the continuation. The proof of hereditary coherence in [S, §1][S] applies after exterior words to each retained prefix. At the initial step one uses the same product identity and the inequalities for $b$ above. The full witnesses used in that identity end below the initial working domain, so they have room whenever this step is retained. If the continuation is discarded, coherence on $B,X,Y$ follows directly from coherence on the original array under the composite word. The extension to auxiliary jumps is [E, §1][E].

At $Z$ let $g=P\cdot J$. Equivalently, copy $J$ by any position witness $Y\to Z$ since $b<Y[0]$. The two upper cuts associated to past columns $X,Y$ satisfy
$$
 \beta=e(Y,Z)c_Y=B(g),\qquad
 \theta=e(X,Z)c_X=e(Y,Z)e(X,Y)c_X>\beta.
$$
Indeed $e(X,Y)c_X$ exceeds the domain endpoint of the $X\to Y$ witness, itself above $b$. Furthermore $P$ fixes $n,Jn$ and $A(J),Jm$. Thus
$$
                 g(n)=Jn,\qquad n<A(g),\qquad Jn<\beta<\theta.
$$
These identities persist with all parameters moved during subsequent passage or exterior transport. In particular $g$ itself need not remain fixed.

## 4. Moving all the signed premises

At $T$ use [E, §§4–5][E], including actual positive exactness tests for the two mobile records of each formula in the finite list, with source $C$ and guard $n$. Carry all required premises by $KI$ and $KJ$ to $Y$. A theorem needed only in classical reasoning can be carried in double-negated form by the original compression rule. For the actual counterexample data use a positive existential with the strengthened matrix, as in [maps.md, §5](maps.md). The transported cuts at this point are explicit assignments.

The record data on the two sides are the original source data and their $J$-images by §2. Since $b<Y[0]$, $J$ itself is an auxiliary jump here, even though one of the transports was $KJ$. For either sign with respective bit predicates $L,G$ the actual sign
$$
 \neg\exists u,v\,[\mathrm{low}(u,n)\land D(J,u,v)\land G(v)\land\neg L(u)]
$$
holds at $Y$, allowing tuples in the same way. Indeed for any exterior word $N$ in this negation use the jump $N\cdot J$, with endpoint $Nb<NY[0]$. It sends the smaller source data to the larger by the square. Given the high bit with witness $W,y$, use $W(N\cdot J),y$ for the low bit on the fresh input. All letters are eligible, composition of local actions gives the required output, and the payload and test prefix agree exactly. This contradicts the inner denial at identity. This argument requires no assumption about the input being in the range of $N$.

For every named object $x$ low at $n$ at $T$, we also have $D(J,KIx,KJx)$ at $Y$. Both actions strictly advance time, and $JKI$ and $KJ$ agree on the enlarged support of $x$ since $KI$ fixes it and $K$ fixes its $J$-image. The strict future slots give the claimed equality in the definition of $D$.

Pass each of these signs and the transported premises from $Y$ to $Z$ by its own position witness. All give the same destination assignment, including $J\mapsto g$, by enlarged coherence. In particular the mobile implications are transferred as whole signs. No record needs to be rebuilt using the new past columns. At $Z$ use the remaining private block for classical reasoning by bounded refutations. The two exactness pairs and two implications give [E, §5, (1)][E] on all inputs. The geometric identifications in §3 hold for arbitrary subsequent exterior words, so the two upper-cut lemmas of [maps.md, §3](maps.md) apply to the specified endpoint and ceiling. This proves the required interface.

## 5. Uniform stock of continuations

Build the main array with the ordinary reserves throughout. Immediately after each main $U$, before using the next main working domain, allocate a separate copy of the construction of §§2–3 for every $S<C<T<U$ among the nonbase main columns and every $1\le q<H$. There is no dependence on the choice of $R$, on the values of any interpreted parameters or on a prospective exterior word. Allocate these copies successively using fresh mark intervals. For the next main domain use a mark strictly above all the results. Thus all additional data required at $U$ end strictly below the next main column start, and the old main stock of full witnesses still has the slack for the next main step. In particular the starting domain of the initial jump out of $T$ exceeds the full endpoints into $T$. The domains of older-source witnesses into the next column are even larger by copying. This justifies the full-witness slack used in §3.

A later thinning can use any retained $V$ after $U$. In particular any exterior action through a retained $V$ can copy all of the selected continuation and $K$. The square identifies its first columns with the formulas for $X,Y$ using the transported data. Strict order, products, coincidence of designated cuts and all relevant endpoint bounds persist. When a compression throws away a tail, a continuation only has to be available if the corresponding later column is retained. Once a private block is in use only its own ordinary reserves are needed. This gives the same closure under successive compressions as in [S, §1][S].

For example with $L$ main nonbase columns and $l\ge1$ ordinary columns per private block, an overestimate for the number of marks is
$$
 H+2+L(H+2)+L^4H\big(3+l(H+2)\big).
$$
The initial extra intervals of a private block pay for $K$ and any preliminary reserve. Each ordinary column costs one initial jump, $H$ edits and one reserve interval. Choose the formula lists first, including the full expansions of the endpoint tests. The private proofs need only the old single-cut derivations, some of their finite expansions, and first-order reasoning from transported assumptions. They use no instance of the covering theorem being proved. Thus their required length $l$ and minimum height can be calculated first. Choose $H$ at least the maximum of the height bounds, including $q+1$ for all transported signs. The main proof fixes $L$ as in the old calculations with the required waits at $T$ and two further columns $U,V$. For a proof with several uses take maxima for the stocks. All these increases are primitive recursive on the proof data. The number of additional jumps and labels of the finite system need not be bounded in terms of the proof alone.

[A]: ../../unf/copying-jumps/UNF-reflection.md
[S]: ../../unf/copying-jumps/UNF-sets.md
[E]: ../../unf/copying-jumps/UNF-embeddings.md
[D]: ../../unf/increasing-lists/README.md
