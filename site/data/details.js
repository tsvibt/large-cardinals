// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file app.js and layout.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: these texts and lists were moved out of the code.
// Updated 2027-01-01 by Claude (claude-opus-5-6): the later column drafts of F have been read.
// Optional extras for single entries, by id. An entry needs none of them.

// The consequence named at the lower pin of a project bar: Con consistency, R₁ Σ₁ soundness, R₂ Π₂ reflection.
export const projectConsequences = {
  DS: "Con", ET: "Con", FP: "Con", EC: "Con", XM: "Con", CS: "Con",
  PV: "Con", SH: "Con", GW: "Con", RW: "Con", "3Q": "Con",
  FC: "R₁", "LP+": "R₁", DD: "R₁", Q: "R₁", F: "R₁", PF: "R₁",
  JI: "R₂", UNF: "R₂",
};

// Rows that stay visible when their family is folded, besides every endpoint of a bar.
export const alwaysShown = ["ah", "h3", "I0", "ss", "sc", "sh", "sub", "ai", "total", "wlw", "m2", "shr"];

// Comparisons are navigation only. They never enter the implication graph.
export const comparisons = {
  GT: ["DS", "TD", "FB"], DS: ["GT", "TD", "FB"], TD: ["GT", "DS"],
  WS: ["FB", "GT"], FB: ["GT", "WS"], FR: ["RW", "K4"], RW: ["FR"],
  K4: ["FR", "KG"], IX: ["AP", "FE"], SR: ["U3"], U3: ["SR"],
  KS: ["KM"], KM: ["KS"], LT: ["ND", "L2"], ND: ["LT", "L2"], L2: ["LT", "ND"],
  WA: ["IS"], IS: ["WA", "LC"], LC: ["IS", "EG"], EG: ["LC", "DC"], DC: ["EG", "OT"],
  PQ: ["IS", "IC"], CD: ["GS", "BD"],
};

// Further notes offered under the statement.
export const moreSources = {
  EC: ["strength", "bids"],
  XM: ["strength"],
  CS: ["srcExact", "srcCover"],
  PV: ["weaker"],
  SH: ["weaker"],
  ET: ["staticRW"],
  FP: ["scale"],
  ST: ["matrixLT"],
  FM: ["matrixLT"],
};

// Extra blocks under the bounds. needs: show the block only while that kind of evidence is visible.
export const notes = {
  F: [
    {
      needs: "paper",
      title: "One-row formulation",
      text: "The new draft replaces both marked rules by one. For each marked a < b < c < d, find a row q with a < q(a) ≤ b, q(b) ≤ c and q(c−1) < d. Here c−1 is the preceding level. The reverse argument uses an extra mark.",
      refs: ["expressions"],
      links: [["FC", "Expression coloring"]],
    },
    {
      needs: "paper",
      title: "Beyond these landmarks",
      text: "The latest column drafts propose reflection for stronger rank-map theories. These proposals rely on the earlier interpretation and proof translation. Two AI readers (Claude) read the bounds for T⁺ and for reflection of truth above the first image in separate jobs; verdict: holds as written, assuming the earlier steps. They stay drafts.",
      refs: ["columns", "gap", "f", "lower"],
    },
  ],
  RW: [
    {
      needs: "paper",
      title: "From play to trees",
      text: "The new paper reductions keep the arithmetic strength while changing how the choices are represented. Static offers fixed before play fail. The maximum-family condition retains the adaptive information.",
      refs: ["matrix", "integerRW", "scale", "staticRW"],
      links: [["FP", "Finite board"], ["ET", "No game"]],
    },
    {
      needs: "lean",
      title: "Also checked",
      text: "The unconditional Lean lower results include external arithmetic reflection for an explicit two-sorted calculus with formula determinacy.",
      refs: ["rwlean"],
    },
  ],
  EC: [
    {
      title: "Which reversals hold?",
      text: "For either return rule the draft gives Rank → Selectors → Bids → original. With separation, Rank and Selectors are equivalent. Exact implies Cover. Bounding the number of exceptions uniformly instead gives a Π⁰₄ presentation of the original pair.",
      refs: ["rankOverview", "bids", "exceptions"],
      links: [["CS", "Related"], ["XM", "Related"], ["PV", "Related"], ["SH", "Related"]],
    },
  ],
  SH: [
    {
      needs: "paper",
      title: "Which feedback matters?",
      text: "For Shared, imposing a closure condition on how later rules read successful owners gives the fine-measure construction without normality. Weakening the mark constraints instead permits finite ineffability levels. Neither argument covers unrestricted Shared.",
      refs: ["sharedRules", "sharedModels", "weaker"],
    },
  ],
  UNF: [
    {
      needs: "paper",
      title: "Another route",
      text: "The variants branch argues that a total preorder table gives an equivalent principle over PA. A linear order implies UNF, with the converse open.",
      refs: ["ordered"],
    },
    {
      needs: "paper",
      title: "Two new questions",
      links: [["JI", "Countable strengthening"], ["BJ", "Selected finite jumps"]],
    },
  ],
};
