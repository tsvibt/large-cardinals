// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
// The glyphs of the principles are by Claude (claude-opus-5-6), 1 January 2027.
const svgNS = "http://www.w3.org/2000/svg";
function part(type, values, parent) {
  const el = document.createElementNS(svgNS, type);
  for (const [name, value] of Object.entries(values)) el.setAttribute(name, value);
  if (parent) parent.append(el);
  return el;
}
const paths = {
  literature: "M12 6Q8 3 2 5v14q6-2 10 1 4-3 10-1V5q-6-2-10 1v14",
  map: "M4 4v16h16 M9 7v7m5-10v14m5-9v5 M7 7h4m1 11h4m1-9h4",
  list: "M9 6h12M9 12h12M9 18h12M4 6h.1M4 12h.1M4 18h.1",
  origins: "M6 6v12m0-8c0 5 12-1 12 5 M4 3h4v4H4z M4 17h4v4H4z M16 15h4v4h-4z",
  implications: "M4 7h14l-4-4m4 4-4 4M4 17h17l-4-4m4 4-4 4",
  find: "M16 16l5 5M18 10.5a7.5 7.5 0 1 1-15 0 7.5 7.5 0 1 1 15 0",
  help: "M21 12a9 9 0 1 1-18 0 9 9 0 1 1 18 0M9 9a3 3 0 1 1 4 2.83Q12 12 12 14m0 3v.1",
  flip: "M7 20V4L3 8m4-4 4 4m6-4v16l4-4m-4 4-4-4",
};
export function icon(name) {
  const s = part("svg", {
    viewBox: "0 0 24 24",
    width: 17,
    height: 17,
    fill: "none",
    stroke: "currentColor",
    "stroke-width": 1.65,
    "stroke-linecap": "round",
    "stroke-linejoin": "round",
    "aria-hidden": true,
  });
  part("path", { d: paths[name] }, s);
  return s;
}

// ---- the glyph of a principle ----
// The outline says where a principle comes from, the filling how well a bound on its strength is supported. A model
// fragment is two small grey pieces. Shape says everything that colour says. The key (bar.js) explains it once.

// The words of a record for a proved bound, as levels. A word that is not here counts for nothing.
const levels = {
  "Lean-checked": "lean",
  "checked by a second reader": "paper",
  "draft": "paper",
  "published": "paper",
  "claimed in a manuscript": "claimed",
  "announced": "claimed",
};
// What a glyph shows, from the entry of a principle and its line in the index of the records (records.py). Nothing is
// judged here: without a record, a proved bound or a recorded reason, the glyph shows the least.
export function features(p, { nature, support = [], beautiful } = {}) {
  const found = support.map((word) => levels[word]);
  return {
    kind: nature === "model-fragment construction" ? "fragment" : "statement",
    origin: p.status ? "literature" : "ours",
    support: ["lean", "paper", "claimed"].find((level) => found.includes(level)) ?? "open",
    beautiful: Boolean(beautiful?.reason && beautiful.by),
  };
}

const ink = { ours: "#58d5f5", literature: "#ffc94d", fragment: "#98a2ae", spark: "#ffffff", dark: "#0d1014" };
// The box is 24 units wide. At 16 pixels a pixel is 1.5 units, so no line is thinner than 2 units and no gap under 3.
const outlines = {
  ours: { whole: "M0-10.6L10.6 0 0 10.6-10.6 0Z", low: "M-10.6 0H10.6L0 10.6Z", dot: 3.9 },
  literature: { whole: "M0-9.8A9.8 9.8 0 0 1 0 9.8 9.8 9.8 0 0 1 0-9.8Z", low: "M-9.8 0H9.8A9.8 9.8 0 0 1-9.8 0Z", dot: 3.9 },
};
const pieces = {
  ours: ["M-2.7-6.4V6.4L-9.1 0Z", "M2.7-6.4V6.4L9.1 0Z"],
  literature: ["M-2.7-6.2V6.2A6.2 6.2 0 0 1-2.7-6.2Z", "M2.7-6.2V6.2A6.2 6.2 0 0 0 2.7-6.2Z"],
};
export function glyph({ kind, origin, support, beautiful }, size = 42) {
  const svg = part("svg", {
    viewBox: "-12 -12 24 24",
    width: size,
    height: size,
    "aria-hidden": true,
    fill: "none",
    "stroke-linecap": "round",
    "stroke-linejoin": "round",
  });
  const fragment = kind === "fragment", color = ink[fragment ? "fragment" : origin], outline = outlines[origin];
  if (fragment) {
    for (const d of pieces[origin]) part("path", { d, fill: color, stroke: color, "stroke-width": 1.4 }, svg);
  } else {
    part("path", { d: outline.whole, fill: support === "lean" ? color : "none", stroke: color, "stroke-width": 2.3 }, svg);
    if (support === "lean") part("path", { d: "M-4.6.6L-1.3 3.9 4.8-3.4", stroke: ink.dark, "stroke-width": 3.1 }, svg);
    if (support === "paper") part("path", { d: outline.low, fill: color }, svg);
    if (support === "claimed") part("circle", { r: outline.dot, fill: color }, svg);
  }
  if (beautiful) {
    const d = "M8.3-12Q8.7-8.7 12-8.3 8.7-7.9 8.3-4.6 7.9-7.9 4.6-8.3 7.9-8.7 8.3-12Z";
    part("path", { d, fill: ink.spark, stroke: ink.dark, "stroke-width": 2.6 }, svg);
    part("path", { d, fill: ink.spark, stroke: ink.spark, "stroke-width": .6 }, svg);
  }
  return svg;
}

// The lines of the key: the glyphs to show, a name, and what it means. The spark has a line only once a record has one.
export function glyphKey(sparkInUse) {
  const both = (more) => ["ours", "literature"].map((origin) => ({ kind: "statement", origin, support: "open", ...more }));
  const [ours, literature] = both();
  return [
    [[ours], "Blue diamond", "from this project"],
    [[literature], "Yellow disc", "from the literature"],
    [both({ kind: "fragment" }), "Two grey pieces", "a model fragment. It asks for finite pieces of a model, or codes truth or proofs; all others are combinatorial statements. The panel has its support"],
    [both({ support: "lean" }), "Full, with a tick", "at least one bound is reported as checked in Lean"],
    [both({ support: "paper" }), "Half full", "at least one bound has a proof on paper: published, or written in this project, drafts included"],
    [both({ support: "claimed" }), "Dot", "a bound is announced, or claimed in a manuscript"],
    [both(), "Empty", "no bound is proved or claimed here"],
    ...(sparkInUse ? [[both({ support: "paper", beautiful: true }), "White spark", "recorded as especially simple and beautiful; the record gives the reason"]] : []),
  ];
}
export const glyphNote = "The filling shows the best support for any one bound on the strength. It does not say that the exact strength is known.";
