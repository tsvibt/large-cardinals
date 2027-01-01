> **Provenance.** Imported 2026-12-31. Source: branch cardinals/huge-elementary, commit 9f28ae89a5b2, path jobs/2026-12-26-huge-elementary-6/endpoint.md in the project's private working repository. Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# A five-mark table with short rows

[General construction](README.md) · [Two earlier labels][pairs] · [Previous five-mark table][five]

**There is a 1,766-element example of P on the five marks $0,1,2,4,16$.** It has exactly 17 ordinary levels. Every proper row with a visible first move dies immediately after that move's **output level**, or earlier. All ten marked triples have unique witnesses. The size is an upper bound. No minimality of the number of labels is claimed.

This is a separately checked modification of the dyadic construction at heights 3 and 4. It coexists with $2\to4\to16$, the row missing in the unmodified construction. In the [previous example][five] two early labels collapse together. Here the same two labels stay distinct. They have identical left rows on the entire table. A later crossing separates them. Thus having a genuine higher overlap at the first possible scale does not force the long-row behavior.

## 1. The additional map

Use the notation of [the construction](README.md), with original stages $B=A_1,C=A_2,M=A_3,D=A_4$. The 36 labels in $C$ have an injective homomorphism $H:C\to D$ with level action

$$
(0,1,2,3,4,\infty)\longmapsto(0,1,4,5,16,\infty).
$$

Here is an explicit description, implemented in [endpoint.py](endpoint.py). Use the endpoint stretch $h=H_{(0,2)}:B\to C$. For the doubled part of $C$, send each of $J(a),i_b(a),X_a$ to the label with the same outer symbol in $M$ with $h$ applied to each index, then stretch the last level of $M$ to the last level of $D$. There is also the original extra family in $C$. Set

$$
H(Y_{(1,2),p})=H(J(p))*Y_{(2,3,4),e}.
$$

The script checks the two exceptional identifications, every level and cut, the bottom jump, and all 1,296 products. This construction uses the full source including its extra rows. Simply stretching a hypothetical row with trajectory $2\to4\to8$ cannot work, by the earlier width calculation.

The old $M$ lacks a row acting by $\rho_4 H\rho_3$. Its one candidate with first move $2\mapsto4$ disagrees on 54 of 186 arguments. Projecting one step further works. On $C$ we have $\rho_3\rho_4 H=L_{J(j_B)}$.

## 2. Three extra families

Keep $B,C$ unchanged. The executable definition [extend.py](extend.py) rebuilds stages 3 and 4, with 220 and 2,226 elements respectively. It uses the same tuples for old labels, so the old $H$ may be used directly. The displayed tags

$$
Q=(0,2,3),\qquad R=(0,2,4),\qquad W=(0,3,4)
$$

are **names**. In particular $Q$ does not prescribe an ordinary substitution of bits. Introduce the family $Y_{Q,p}$ at stage 3 and the families $Y_{R,p},Y_{W,p}$ at stage 4. Their levels are all 2. Use the old rules for projection, exceptional identifications and the upper action. For the predecessor rows in these rules use respectively

$$
R_{(0,2)}\text{ at stage 2},\qquad Y_{Q,e}\text{ at stage 3},\qquad R_{(0,3)}\text{ at stage 3}.
$$

The old active map $Z=(0,1,3,4)$ needs one extra transport rule $Z\star Q=W$. In particular $H_Z(Y_{Q,p})=Y_{W,H_{(0,1,3)}(p)}$. For the new lower rows use

$$
Y_{f,p}*y=J(p)*T_f(\rho_i y),\qquad
T_Q=\rho_4 H,\quad T_R=H\rho_3,\quad T_W=H_Z\rho_4 H\rho_3,
$$

at the target stage $i$ of each family. The projection compatibility and product preservation of all three $T_f$ are checked over their whole sources. The middle formula makes $R$ the desired new crossing, and the other two supply its projection and the required image of that projection.

The three generators are the original $X_e$ at stage 1, $Y_{(1,2),e}$ at stage 2, and $Y_{R,e}$ at stage 4. Take the earlier ones up by the inclusions $i_{K_0}$. They give

$$
0\to1\to2,\qquad 1\to2\to4,\qquad 2\to4\to16.
$$

These are exactly the consecutive marked triples. The computation also finds every other required triple directly.

## 3. Reduction and the two identical left rows

The raw table has 2,226 labels. The generated subalgebra has 2,050. Use [reduce.py](reduce.py) to start with the level partition of this subalgebra and refine each class by the two ordered lists of current classes obtained by multiplying on the left and right by each element. The stable partition is a congruence. The script verifies the quotient map on every pair, preserves every level and checks all ten marked triples. The result has 1,766 elements. Reducing the entire raw table instead gives 1,773.

Write $U_3$ for the cut at 3, and $c,b,r$ for the three generators, clipping $c$ by $U_3$. Set

$$
x=r*b,\quad v=(c*c)*c,\quad z=U_3(b*c).
$$

The projected prefix through level 2 has ten labels in the reduced generated table. Both $v$ and $z$ have mask $(2)$ and their full left rows coincide. Nevertheless $v\ne z$. The visible outputs of the next products are

| Product | New table | [Earlier five-mark table][five] |
|---|---|---|
| $x*v$ | $8$ | $8,9,10,11$ |
| $x*z$ | $8,9,10,11$ | $8,9,10,11$ |
| $x*c$ | $4,5,6,7,8$ | $4,5,6,7,8,9,10,11$ |

The new readings hold before and after reduction. Compare [the domain calculation][pairs]. The same marked trajectories can come with genuinely different behavior under a second application. This also gives a five-mark example satisfying absorption on **all** ordinary levels. A row carrying $a$ to $b>a$ kills every $c>b$ since its first image is at most $b$.

## 4. Reproduce the checks

Run in this directory with Python 3.9+, assertions enabled, NumPy for the reduction, and a C++17 compiler. The expanded calculation can use several GB of RAM from caching nested products. Keep the files on the same machine. They contain native 32-bit unsigned integers.

~~~sh
python3 extend.py table
python3 reduce.py table.4 table.q
g++ -std=c++17 -O3 verify_extension.cpp -o verify_extension
./verify_extension table.3
./verify_extension table.4
./verify_extension table.q
~~~

The [C++ verifier](verify_extension.cpp) checks closure, both identity laws, the cube comparison against every assigned level pair and the distributive law on every ordered triple. It is separate from the code that computes products. For the full stage 4 this covers 11,029,999,176 triples. The quotient is also tested independently.

This is a finite computational proof. It does not give the next crossing $2\to16\to65536$ or justify the same changes at arbitrarily many heights. That repeated use of the new map is an open construction problem. See the [revised growth test][overlap].

[pairs]: ../2026-12-26-huge-lower-6/README.md
[overlap]: ../2026-12-26-huge-lower-6/overlap.md
[five]: ../2026-12-26-huge-elementary-2/README.md
