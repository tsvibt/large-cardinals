// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file inference.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: split, the rules are here and the search is in app/inference.js.
// The only implications the atlas computes with. Catalogue links in hierarchy.js also include draft
// comparisons, interpretations and rank models, which are not premises here. app/inference.js composes
// these rules. The first argument of each rule says what kind of witness the consequence has.
// Corrected 2026-12-31 by Claude (claude-opus-5-6): the reason for the step from Tₚ to class-many ineffables.
import { rows } from "./catalog.js";
import { archive } from "./archive.js";

const ids = Object.fromEntries(rows.map((r) => [r.id, r]));
export const rules = [];
function rule(mode, from, to, reason, refs, archived = false) {
  if (!ids[from] || !ids[to]) throw Error("Unknown comparison " + from + " → " + to);
  const label = ids[from].links.find(([id]) => id === to)?.[1];
  reason ||= label;
  if (!reason) throw Error("Missing justification " + from + " → " + to);
  rules.push({
    from,
    to,
    mode,
    reason,
    archived,
    refs: refs || [...new Set([...ids[from].refs, ...ids[to].refs])],
  });
}
const same = (...args) => rule("same", ...args);
const implies = (...args) => rule("exists", ...args);
const limit = (...args) => rule("limit", ...args);
const ambient = (...args) => rule("ambient", ...args);
const rank = (...args) => rule("rank", ...args);
function links(fn, graph) {
  for (const [from, targets] of Object.entries(graph)) {
    for (const to of targets.split(" ")) fn(from, to);
  }
}

links(implies, {
  I0: "I1 I3",
  I1: "I2 I3",
  I2: "I3",
  I3: "hn",
  hall: "hn",
  hn: "h2",
  hs: "ss",
  ah: "vv",
  pcv: "vv",
  nv: "vv",
  vv: "v",
  vps: "pce",
  s: "ww",
  swclass: "pcw pcstrong",
  wlw: "ww",
  pcw: "ww",
  wm: "ww",
  ww: "wf w",
  wf: "wn",
  wn: "w",
  pcm: "om",
  om: "nm",
  nm: "m",
  m: "zero",
  erdalpha: "erd",
  erd: "ine",
  tp: "pcine",
  iiter: "pcine",
  diag: "pcma",
  limi: "omi",
  pci: "omi",
  omi: "ni",
  ni: "i",
});
links(same, {
  nh: "h3",
  h3: "h2",
  h2: "a2 h",
  a2: "h",
  superh: "h s",
  sah: "ah s",
  h: "ah",
  ah: "v",
  ce: "e",
  s: "sc m w wlw",
  sc: "m",
  ss: "sh",
  sh: "m",
  strong: "m",
  mkp: "mk",
  mk: "mo",
  mo: "mn",
  mn: "m2",
  m2: "m",
  m: "real superram sram ine",
  superram: "sram",
  sram: "ram",
  ram: "wram",
  wram: "wc",
  nine: "nai",
  nai: "nsub",
  nsub: "sub",
  ine: "ai i",
  ai: "sub",
  uplift: "up",
  up: "i",
  shr: "unfoldable total",
  unfoldable: "wc",
  total: "pi wc",
  pi: "wc",
  iterma: "ma",
  limi: "i",
  i: "weakI",
  wma: "weakI",
});
implies("base", "pa", "Interpret arithmetic on ω in either ZF or ZFC.", ["sep"]);
implies("hn", "nh", "Instantiate the scheme at the requested standard finite degree.", ["intro"]);
same("superh", "sah", "Weaken closure at every target while keeping the critical point.", ["huge"]);
same(
  "ah",
  "ss",
  "Closure under sequences shorter than the inaccessible image puts every lower rank in M.",
  ["huge", "martin"],
);
limit(
  "ah",
  "v",
  "The target sees κ as Vopěnka by agreement on the relevant rank. Reflect κ between each fixed bound and j(κ).",
  ["huge", "vp"],
);
rank(
  "v",
  "e",
  "Use the A-extendible characterization below κ and encode an arbitrary lower bound in A. The embedding heights only range below κ.",
  ["vp"],
);

same(
  "v",
  "wlw",
  "The Vopěnka test implies Woodinness at κ. Internally the extendibles below κ give unboundedly many Woodins, whose local extender tests are absolute to V.",
  ["vWoodin", "vp", "martin"],
);
ambient(
  "vps",
  "ce",
  "For each fixed n, use an ordinal parameter to force the critical point above the given bound in Bagaria’s Theorem 4.12. The scheme allows these parameters.",
  ["correct"],
);
ambient(
  "ordW",
  "strong",
  "In the stated class theory test the singleton predicate {α}. A witness κ ≤ α would move α above the requested height, violating agreement. Thus κ > α and forgetting the predicate gives strength.",
  ["wilson"],
);
ambient(
  "tplus",
  "e",
  "The definition explicitly quantifies over arbitrarily high extendible target heights. This uses only the hypothesis itself, independently of the proposed derivation from F.",
  ["columns"],
);
same(
  "e",
  "s",
  "For any λ ≥ κ use an extendibility map with source high enough for the subsets of Pκ(λ). The seed j″λ derives a fine normal κ-complete measure on Pκ(λ).",
  ["correct", "compact"],
);
const lift =
  "Choose a witness e to (κ+1)-extendibility. For any bound take an extendibility map j on a rank containing e and its source and target, with j(κ) above the bound. Then j(e) witnesses (j(κ)+1)-extendibility between actual set ranks. The derived extender gives superstrongness in V. See the end of Bagaria’s proof of Proposition 2.4.";
ambient("e", "ss", lift, ["correct"]);
same(
  "e",
  "uplift",
  "Restrict a tall extendibility map to Vκ. It fixes Vκ pointwise and takes the predicate A to j(A). Choose enough extra ranks so j(κ) is inaccessible in V.",
  ["correct", "uplifting"],
);
limit(
  "ce",
  "e",
  "Σ₄ correctness reflects the existence of an extendible above each bound below κ. Extendibility is Π₃, so the witnesses in Vκ also work in V.",
  ["correct"],
);
ambient(
  "ce",
  "s",
  "Vκ has unboundedly many supercompacts. This Π₄ assertion transfers by Σ₄ correctness. Supercompactness is Π₂, using the normal fine measure test inside every sufficiently tall full rank.",
  ["correct", "extraCorrect"],
);
ambient("vps", "e", "The scheme with parameters yields extendibles above each ordinal parameter.", [
  "correct",
]);
ambient(
  "up",
  "i",
  "The elementary extension heights are arbitrarily large inaccessibles by definition.",
  ["uplifting"],
);
same(
  "s",
  "rem",
  "Magidor’s small-embedding characterization already supplies the rank embeddings in V. Allowing a forcing extension weakens the requirement.",
  ["virtual", "correct"],
);
same(
  "rem",
  "total",
  "Take a sufficiently tall target to interpret the fixed finite types. Use a generic small embedding with the predicate in its range. The critical point gives a reflecting rank, since the source predicate is the original predicate restricted there. Both rank structures are from the ground universe.",
  ["virtual", "remarkable"],
);
same(
  "rem",
  "nine",
  "Schindler gives n-ineffability for each fixed finite n in the stationary partition formulation. Translate with Baumgartner’s characterization.",
  ["remarkable", "finite"],
);
same(
  "s",
  "strong",
  "Take closure at least as large as the cardinality of the requested rank. The target contains that rank.",
  ["martin", "compact"],
);
same(
  "sh",
  "wlw",
  "A Shelah cardinal is Woodin and a normal measure concentrates on smaller Woodins. See Theorem 6.2.8.",
  ["martin"],
);
same("wlw", "w", "Woodinness is the first conjunct.", ["martin"]);
limit(
  "wlw",
  "w",
  "The limit requirement supplies arbitrarily large Woodins below κ. Woodinness there is determined by local extenders.",
  ["martin"],
);
implies(
  "wlw",
  "wm",
  "Choose ω Woodins below the regular limit. A measurable above their supremum is available below the limit.",
  ["martin"],
);
implies(
  "pcw",
  "wm",
  "Choose ω Woodins, then a further Woodin above their supremum. It is a limit of measurables.",
  ["martin"],
);
implies("pcs", "swclass", "Each supercompact is both strong and Woodin, giving both proper classes.", [
  "martin",
  "compact",
]);
for (const from of ["strong", "sh"]) {
  same(
    from,
    "mkp",
    (from === "sh" ? "Use f(α) = α + 2 in the Shelah test. " : "Choose height κ + 2. ") +
      "The resulting (κ + 2)-strength gives maximal Mitchell order, in particular at least κ⁺. See Proposition 3.2.",
    ["mitchellMax", "martin"],
  );
}
limit(
  "w",
  "m",
  "The local strength witnesses are unbounded and yield genuine normal measures below the Woodin cardinal.",
  ["martin"],
);
implies(
  "m2",
  "om",
  "Measurables are unbounded below the critical point, so choose an increasing ω-sequence.",
  ["mitchell"],
);
implies("w", "om", "Choose an increasing sequence of measurables below the Woodin cardinal.", ["martin"]);

const normal =
  "For a fixed finite arity, induct on the arity and take diagonal intersections in a normal measure. The homogeneous set has measure one, hence is stationary.";
same("m", "nine", normal + " Use the (n+1)-tuple characterization of n-ineffability.", [
  "finite",
  "ineff",
]);
implies(
  "pcm",
  "tp",
  normal + " Apply this above every ordinal bound, separately for each standard arity.",
  ["finite", "ineff"],
);
implies(
  "pcm",
  "iiter",
  "For each list, the normal ultrapower supplies a common branch agreeing on a measure-one set. Intersect it with any measure-one input. Induction keeps all measure-one sets positive at successors and at every limit of the indicated iteration.",
  ["f", "ineff"],
);
ambient(
  "tp",
  "nine",
  "Fix standard n ≥ 2. Apply Tₚ at arity n+1 above any bound and use Baumgartner’s equivalence, Theorem 2.6. Witnesses may vary with n.",
  ["finite", "guide"],
);
ambient("tp", "ine", "Tₚ itself asks for arbitrarily large regular uncountable cardinals with the partition property at each arity. At arity two this property is equivalent to ineffability, so there are arbitrarily large ineffable cardinals.", [
  "finite",
]);
for (
  const [a, b] of [["m", "superram"], ["superram", "sram"], ["sram", "ram"], ["ram", "wram"], [
    "wram",
    "ine",
  ]]
) {
  limit(
    a,
    b,
    a === "wram"
      ? "Gitman, Theorems 1.7 and 3.7. There are completely ineffable cardinals unbounded below κ. The least Ramsey itself is not ineffable."
      : "Gitman, Theorem 1.7, gives the limit assertion. These small-model or partition witnesses below κ are absolute to Vκ.",
    ["ramsey"],
  );
}
same(
  "wram",
  "ai",
  "Gitman’s weak ineffability is the unbounded agreement property called almost ineffable here. See Theorem 3.3.",
  ["ramsey"],
);
same(
  "ram",
  "rowbottom",
  "The simultaneous partition property gives the Rowbottom thinning property. See Jech, §17.",
  ["partitions"],
);
same(
  "rowbottom",
  "jonsson",
  "Map colors outside ω₁ to zero, leaving colors below ω₁ unchanged. Since ω₁ < κ, thin to countably many resulting colors. An omitted nonzero color below ω₁ was omitted originally.",
  ["partitions"],
);
for (const [a, b] of [["nine", "nai"], ["nai", "nsub"], ["ine", "ai"], ["ai", "sub"]]) {
  limit(
    a,
    b,
    "Baumgartner’s limit theorem gives κ many lower witnesses at the same arity. These list tests are local. See Theorem 2.2.",
    ["finite"],
  );
}
same("nine", "ine", "Lower the tuple arity to one, using Theorem 2.1.", ["finite"]);
same("nai", "ai", "Lower the tuple arity to one, using Theorem 2.1.", ["finite"]);
limit(
  "nsub",
  "ine",
  "Lower to 2-subtle at the same cardinal, then apply the limit clause of Theorem 2.2 for k = 1.",
  ["finite"],
);
same(
  "ai",
  "wc",
  "Almost ineffability implies weak compactness. Subtlety alone does not give weak compactness at the same cardinal.",
  ["linear"],
);
same("sub", "i", "Subtle cardinals are strongly inaccessible. See Theorem 2.3.", ["finite"]);
rank(
  "sub",
  "uplift",
  "Hamkins and Johnstone, Theorem 7. Stationarily many smaller cardinals are strongly uplifting as computed in Vκ.",
  ["uplifting"],
);
same("uplift", "shr", "Hamkins and Johnstone, Theorem 6, gives strong unfoldability at κ.", [
  "uplifting",
]);
same(
  "wc",
  "hyper",
  "Induct on β < κ. Reflect the earlier stage D(κ,β) together with an arbitrary club and bound by Π¹₁ indescribability. Earlier D tests below κ are first-order over Vκ, and the top club test is universal second-order.",
  ["wcNote", "mahloNote"],
);
implies(
  "pcwc",
  "diag",
  "At a weakly compact κ the diagonal test holds by induction. Reflect that Π¹₁ test with an arbitrary club predicate and bound to obtain stationarily many diagonal witnesses below κ. Apply at arbitrarily large κ.",
  ["wcNote", "mahloNote"],
);
same(
  "hyper",
  "iterma",
  "Take any specified earlier stage α below κ, restricting the diagonal quantifiers.",
  ["mahloNote"],
);
same(
  "ma",
  "limi",
  "Stationarily many inaccessibles are unbounded. The Mahlo cardinal itself is inaccessible.",
  ["mahloNote"],
);
same("ma", "wma", "The stationary set of inaccessibles consists of regular cardinals.", ["mahloNote"]);
ambient(
  "diag",
  "hyper",
  "The outer unbounded quantifier supplies diagonal witnesses above every bound.",
  ["mahloNote"],
);

const notes = {
  e: [
    "Supercompactness is Π₂. For each bound below κ, reflect the Σ₃ assertion that a supercompact exists above it, using κ itself in V. Σ₃ correctness also makes the reflected witnesses supercompact in V.",
    "extraCorrect",
  ],
  s: [
    "Martin, Theorem 6.2.6, gives a normal measure concentrating on superstrong cardinals below κ.",
    "martin",
  ],
  ss: [
    "Martin, Theorem 6.2.7, gives a normal measure concentrating on Shelah cardinals below κ.",
    "martin",
  ],
  sh: [
    "Martin, Theorem 6.2.8, gives a normal measure concentrating on Woodin cardinals below κ.",
    "martin",
  ],
  w: [
    "Use the predicate to impose an arbitrary lower bound. The resulting strongness witnesses cover every height of Vκ. They need not cover heights above κ.",
    "martin",
  ],
  m2: [
    "A normal measure sees κ measurable in its ultrapower. Reflect κ between each fixed lower bound and its image.",
    "mitchell",
  ],
  m: ["Gitman, Theorem 1.7, even gives super Ramsey witnesses below κ.", "ramsey"],
  wc: ["Π¹₁ reflection with a club predicate gives Mahlo cardinals unbounded below κ.", "wcNote"],
  ma: ["The definition gives stationarily many inaccessibles below κ.", "mahloNote"],
};
for (const [from, to] of archive.pairs) {
  const [reason, ref] = notes[from] ||
    [
      "This internal comparison is recorded in the project diagram. The calculation uses it only inside the indicated rank.",
      "huge",
    ];
  rule(["h3", "h2", "h", "w"].includes(from) ? "rank" : "limit", from, to, reason, [
    "archive",
    ref,
    ...(from === "e" ? ["correct"] : []),
  ], true);
}

// The theory nodes denote their axioms. A soundness bound on a bar
// is additional information and never becomes a premise in this graph.
implies(
  "m",
  "usub",
  "Fix a normal measure. Finite induction gives homogeneous sets for every finite arity, uniformly in the degree. This supplies the single quantified subtlety axiom.",
  ["strength", "finite"],
);
implies("usub", "tsub", "Instantiate the quantified axiom at each standard numeral.", ["strength"]);
implies(
  "tp",
  "tsub",
  "For each fixed degree, stationary partitions one arity higher give ineffability at that degree, hence subtlety. This gives a scheme.",
  ["finite", "strength"],
);
implies("tsub", "nsub", "Take the corresponding fixed standard degree axiom.", ["strength"]);
implies(
  "s",
  "ds",
  "At each finite beth degree take the supercompactness measure. This supplies the separate axioms.",
  ["weaker", "compact"],
);
implies("sc", "dp", "Use the fine ultrafilter characterization at each beth degree.", [
  "weaker",
  "compact",
]);
implies("ds", "dp", "With the same finite base, forget normality at each standard degree.", ["weaker"]);
implies("om", "twoMR", "Use the third measurable as a Ramsey cardinal above the first two.", [
  "leftmost",
  "ramsey",
]);
implies("twoMR", "m", "Take the first measurable.", ["leftmost"]);
implies("twoMR", "ram", "Use the specified Ramsey witness.", ["leftmost"]);

implies(
  "tsub",
  "srp",
  "For each standard k ≥ 2, take a k-subtle cardinal. There is a (k−1)-ineffable below it, hence a regular k-SRP witness by Theorems 2.2 and 2.6. Arity two also supplies arity one.",
  ["finite", "fReduce"],
);
const regularSRP =
  "Pass to the regular cofinality via a continuous cofinal sequence. A stationary homogeneous set meets its club range stationarily, so the indices yield the regular-witness version. Countable cofinality is excluded by coloring by the first coordinate in a split into two cofinal pieces. ";
implies("srp", "ine", regularSRP + "At arity two apply Theorem 2.6 for ineffability.", [
  "finite",
  "fReduce",
  "ineff",
]);
implies("srp", "nine", regularSRP + "At each fixed arity n+1, Theorem 2.6 gives n-ineffability.", [
  "finite",
  "fReduce",
]);
implies("mahScheme", "ma", "Use the first standard degree.", ["fEq", "fPaths"]);
implies("base", "atr", "In set theory, use recursion along each coded well-order of naturals.", [
  "bekl",
  "fTrees",
]);
implies(
  "base",
  "aca",
  "Interpret the second sort by the power set of ω. Separation gives comprehension and induction holds for every formula.",
  ["worms"],
);
implies(
  "atr",
  "pa",
  "Recursion along a singleton yields arithmetic comprehension and hence arithmetic induction.",
  ["bekl"],
);
implies("aca", "pa", "Restrict induction to first-order formulas.", ["worms"]);
implies("pa", "is1", "Restrict the induction scheme to Σ₁ formulas.", ["wormsRev", "braids"]);
// Each class row is the ambient universal closure of a specific predicate.
// Converting back to that row requires an ambient conclusion, never a rank one.
export const classOf = {};
for (const r of rows) {
  const target = r.classMember;
  if (!target) continue;
  classOf[target] = r.id;
  ambient(r.id, target, "This is the defining unboundedness assertion.", r.refs);
}

