> **Provenance.** Imported 2026-12-31. Source: branch cardinals/f-rank-and-extensions, commit 6f4d14151a99, path jobs/2026-12-29-f-agreement/README.md in the project's private working repository. Written 2026-12-29 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: 3 links remapped. Not peer reviewed.

# Agreement at one point for Full-Domain Triples

29 December 2026 · Paper proofs for review · [Original inclusion](../bounded-reflection/agreement.md) · [Definition of F and scope](../normality/README.md)

**Open.** The arguments are in ZFC under the indicated embedding hypotheses of the proposed interpretation from F. We have not proved the full inclusion, weak reflection $W(r,a)$, or $\mathrm{PA}+F\vdash R(\mathrm{ZFC}+\mathrm{huge})$. These are paper arguments without Lean verification.

## 1. The question

Let $r\mapsto a\mapsto b$ under the old elementary map $j:X\to Y$. Write $h=j|V_a$, $I=\{x\subseteq a:\operatorname{otp}(x)=r\}$, and $U_0$ for the old seed measure testing at $h\,''a$. The old coding set $E\in U_0$ is as in the original inclusion. For $x\in E$, let $q_x=x\cap r$ and let $e_x:r\to x$ enumerate $x$ increasingly. Use the lower choices $\vec C$ from the original inclusion, and put $C=h(\vec C)(r)$. We want a single $x\in E$ with
$$
          G_x=\{y\in C_{q_x}:e_x\,''y\in C\}=C_{q_x}.
$$

Weak stationarity means meeting every closure requirement given by one single-valued function on finite subsets. The lower sets are weakly stationary counterexamples to weak reflection where available, with the full set as default. For these choices even weak stationarity of one $G_x$ would establish $W(r,a)$, hence give the full default at $C$. The [list criterion](../selector-lists/reflection.md) would then handle every list of $a$ selectors. Simultaneous normality for all $2^a$ selectors remains a further question.

## 2. Two results with different quantifiers

**Keep $h$ fixed.** Start with [fixed §§1–3](fixed.md). For almost every $q$ in the normal measure derived from $h$, for every $\alpha<r$, there is $x$ with $q_x=q$ giving exact agreement in both directions for all $y\in\mathcal P_q(\alpha)$. We can first restrict the points to any old large set. The prefixes realizing this carry coherent $a$-complete ultrafilters with prescribed products at a normal-measure-large set of levels. The direct limit is well-founded and contains every proper initial segment of the resulting branch through the moved tree. That branch is cofinal in the moved endpoint and cannot itself be in the limit model. [Fixed §§4–5](fixed.md) also handles old lists of fewer than $r$ tests per point on an old large set.

**Choose $h$ after the tests.** Start with [adaptive](adaptive.md). At a predicting $r$, fix the refined lower sequence just once. Prescribe up to $r$ tests per point, including rules that can consult the eventual upper set with a separate support for each finite argument. A single map makes $G_x$ meet every prescribed test cofinally under inclusion at points forming a set positive for every old seed. One full fine $r$-complete extension can concentrate on that set. This still leaves open an arbitrary exclusion test depending on the whole trace.

## 3. Supporting proofs and next step

* [Trees](trees.md) proves the pruning and coherent measure construction used for the exact agreement tree. It also treats arbitrary predicates belonging to every normal fine measure. The example in §4 separates large splitting and extendibility from the stronger projection property.
* [Prediction](prediction.md) proves that under failure, one sequence can realize all upper counterexamples of the chosen kind. It characterizes feasible bounded requests and checks why an indiscriminate average can lose old normality.
* [Decisions](decisions.md) shows what a nonreflection name would force in each cone of the intermediate forcing and gives a sufficient compatibility condition.

A next test is to fix $h$ and replace the width $<r$ in [fixed §4](fixed.md) by width $r$, asking even for one point for each old list assignment. The proof at width $<r$ cannot simply bound the target witnesses when the list contains all constant tests. Another route would be to show that a tree in [fixed §1](fixed.md) has a cofinal branch using its special agreement conditions. The limit computation rules out using the raw sequence of ultrapower representatives as an internal branch. It does not rule out other branches.

There is a reason to be cautious about seeking a continuous choice of exclusion tests solely from nonreflection on one point. Even locally, for a fixed eligible $x$, no rule satisfying the support property in [adaptive §4](adaptive.md) can exclude every nonreflecting family on $x$. Start with the empty family, compute the rule there, and add just the one closed witness from that proof. A singleton family of small sets still reflects nowhere. A successful use of the larger embeddings would need additional structure.
