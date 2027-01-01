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
// Five independent marks, each with one meaning: the picture (and its colour), the outline, solid or open, the sign at the
// lower corner, and the scale at the right edge. A model fragment is grey, with a broken outline. Shape says everything that
// colour says. The key (bar.js) explains it once.

// The words of a record for a proved bound, as levels. A word that is not here counts for nothing.
const levels = {
  "Lean-checked": "lean",
  "checked by a second reader": "checked",
  "published": "checked",
  "draft": "draft",
  "claimed in a manuscript": "draft",
  "announced": "draft",
};
// What a glyph shows, from the entry of a principle, its line in the index of the records (records.py), the notion that it
// was drawn from and the ends of its bar (both from layout.js). Nothing is judged here: what is not recorded is not drawn.
export function features(p, { nature, support = [], beautiful, class: form = null } = {}, source = null, scale = null) {
  const found = support.map((word) => levels[word]);
  return {
    kind: nature === "model-fragment construction" ? "fragment" : "statement",
    origin: p.status ? "literature" : "ours",
    support: ["lean", "checked", "draft"].find((level) => found.includes(level)) ?? "open",
    source,
    form,
    scale,
    beautiful: Boolean(beautiful?.reason && beautiful.by),
  };
}

const ink = { fragment: "#a3adb8", plain: "#b9c4cf", sign: "#ffffff", dark: "#0d1014", rule: "#5d6a77" };
// The pictures lie in a box of 11 units around the middle. `line` is drawn with a pen, `area` is filled.
const pictures = {
  rank: { name: "Rank into rank", color: "#d99bff", line: "M4.3-2.4A5 5 0 1 0 5 .6M5.2-5.2V-1.6H1.6" },
  huge: { name: "Huge, n-huge", color: "#ff8a8a", line: "M-4.6.4L0-4.4 4.6.4M-4.6 5L0 .2 4.6 5" },
  vopenka: {
    name: "Vopěnka to supercompact",
    color: "#ffb054",
    area: "M-5.4 2.4A2.5 2.5 0 1 0-.4 2.4 2.5 2.5 0 1 0-5.4 2.4ZM-1.6-2.1A3.4 3.4 0 1 0 5.2-2.1 3.4 3.4 0 1 0-1.6-2.1Z",
  },
  woodin: { name: "Woodin, strong", color: "#7fdc78", line: "M0 5.4V1L-4.4-4.6M0 1L4.4-4.6M0 1V-5" },
  measurable: { name: "Measurable, Ramsey", color: "#4fd8cc", line: "M-5-3.6V3.8H5V-3.6M-1.7 3.8V.4M1.7 3.8V.4" },
  subtle: { name: "Subtle, ineffable", color: "#6fb6ff", line: "M-5-4.2H-1.4M-5 0H1.8M-5 4.2H5" },
  mahlo: {
    name: "Mahlo, inaccessible",
    color: "#f49ac8",
    line: "M0-4.7A4.7 4.7 0 0 1 0 4.7 4.7 4.7 0 0 1 0-4.7Z",
    area: "M0-1.7A1.7 1.7 0 0 1 0 1.7 1.7 1.7 0 0 1 0-1.7Z",
  },
  arithmetic: { name: "Arithmetic", color: "#e8dc9a", line: "M-4.4-4.4V4.4M0-4.4V4.4M4.4-4.4V4.4" },
};
// More corners, more quantifiers.
const outlines = {
  round: "M0-9.4A9.4 9.4 0 0 1 0 9.4 9.4 9.4 0 0 1 0-9.4Z",
  square: "M-8.5-8.5H8.5V8.5H-8.5Z",
  hexagon: "M0-10L9.1-5V5L0 10-9.1 5V-5Z",
  octagon: "M-4-9.4H4L9.4-4V4L4 9.4H-4L-9.4 4V-4Z",
  diamond: "M0-10.9L10.9 0 0 10.9-10.9 0Z",
  arch: "M-8.5 8.5V-.9A8.5 8.5 0 0 1 8.5-.9V8.5Z",
};
export function outlineOf(form) {
  if (!form) return "arch";
  const [, letter, upper, lower] = form.match(/^(\w+)\^(\d)_(\d)$/);
  return letter === "Pi" && upper === "0" && lower > 0 ? ["round", "square", "hexagon", "octagon"][Math.min(lower, 4) - 1] : "diamond";
}

// left, top, width and height of the part that is shown, and the height in pixels
const drawing = ([left, top, width, height], size) =>
  part("svg", {
    viewBox: [left, top, width, height].join(" "),
    width: size * width / height,
    height: size,
    "aria-hidden": true,
    fill: "none",
    "stroke-linecap": "round",
    "stroke-linejoin": "round",
  });
function picture(source, color, parent) {
  const { line, area } = pictures[source] ?? {};
  if (line) part("path", { d: line, stroke: color, "stroke-width": 2.1 }, parent);
  if (area) part("path", { d: area, fill: color }, parent);
}
// The sign at the lower corner, around a point.
function sign(support, parent) {
  const at = (values) => part("path", { transform: "translate(6.8 7.8)", ...values }, parent);
  const disc = (r) => `M0-${r}A${r} ${r} 0 0 1 0 ${r} ${r} ${r} 0 0 1 0-${r}Z`;
  if (support === "lean") {
    for (const [stroke, width] of [[ink.dark, 5.4], [ink.sign, 2.4]]) at({ d: "M-3 0L-.8 2.4 3.2-2.4", stroke, "stroke-width": width });
  } else if (support !== "open") {
    at({ d: disc(4.1), fill: ink.dark });
    at(support === "checked" ? { d: disc(2.8), fill: ink.sign } : { d: disc(2.1), stroke: ink.sign, "stroke-width": 1.5 });
  }
}
// The bar of the map on a small scale, with the strongest notions at the top. 0 is the top and 1 the bottom.
function ruler(scale, parent) {
  const y = (share) => Math.round(10 * (-9.3 + 18.6 * share)) / 10, line = (d, stroke, width, more) => part("path", { d, stroke, "stroke-width": width, ...more }, parent);
  line("M13.6-10.6V10.6", ink.rule, 1.3);
  if (!scale) return;
  if (scale.bottom === null) line(`M11.6 ${y(scale.top)}H15.6`, ink.sign, 2.3, { "stroke-linecap": "butt" });
  else line(`M13.6 ${y(scale.top)}V${y(scale.bottom) + .01}`, ink.sign, 3.6);
}
export function glyph({ kind, origin, support, source, form, scale, beautiful }, size = 42) {
  const svg = drawing([-12, -12, 28, 24], size), body = part("g", { transform: "translate(-1.2 -.8)" }, svg);
  const fragment = kind === "fragment", solid = origin === "ours", color = fragment ? ink.fragment : pictures[source]?.color ?? ink.plain;
  part("path", { d: outlines[outlineOf(form)], fill: solid ? color : ink.dark, stroke: color, "stroke-width": 1.9 }, body);
  if (fragment) part("path", { d: "M0-12V-7M0 12V7", stroke: ink.dark, "stroke-width": 5.4, "stroke-linecap": "butt" }, body);
  picture(source, solid ? ink.dark : color, body);
  ruler(scale, svg);
  sign(support, svg);
  if (beautiful) {
    const d = "M-8.3-12Q-7.9-8.7-4.6-8.3-7.9-7.9-8.3-4.6-8.7-7.9-12-8.3-8.7-8.7-8.3-12Z";
    part("path", { d, fill: ink.sign, stroke: ink.dark, "stroke-width": 2.6 }, svg);
    part("path", { d, fill: ink.sign, stroke: ink.sign, "stroke-width": .6 }, svg);
  }
  return svg;
}

// One mark of the glyph alone, for the key.
const samples = {
  picture(source) {
    const svg = drawing([-7, -7, 14, 14], 18);
    picture(source, pictures[source].color, svg);
    return svg;
  },
  outline(form, { solid, broken } = {}) {
    const svg = drawing([-12, -12, 24, 24], 19), color = broken ? ink.fragment : ink.plain;
    part("path", { d: outlines[outlineOf(form)], fill: solid ? color : "none", stroke: color, "stroke-width": 1.9 }, svg);
    if (broken) part("path", { d: "M0-12V-7M0 12V7", stroke: "#14191f", "stroke-width": 5.4, "stroke-linecap": "butt" }, svg);
    return svg;
  },
  sign(support) {
    const svg = drawing([1.8, 2.8, 10, 10], 16);
    sign(support, svg);
    return svg;
  },
  ruler(scale) {
    const svg = drawing([9.6, -12, 8, 24], 21);
    ruler(scale, svg);
    return svg;
  },
};
// The parts of the key, each a heading and its lines: the samples, a name and what it means. A name such as Pi^0_2 is
// printed by bar.js. `value` is what a glyph has in the field `of`. The spark has a part only once a record has one.
export function glyphKey(sparkInUse) {
  const { picture, outline, sign, ruler } = samples, line = (value, sample, name, meaning = "") => ({ value, samples: [sample].flat(), name, meaning });
  const shapes = { "Pi^0_1": "round", "Pi^0_2": "4 corners", "Pi^0_3": "6 corners", "Pi^0_4": "8 corners", "Sigma^1_1": "on its tip; so is any other class" };
  return [
    { of: "source", title: "Picture: what it was drawn from", lines: Object.keys(pictures).map((key) => line(key, picture(key), pictures[key].name)) },
    { of: "form", title: "Outline: the form of the statement", lines: [
      ...Object.entries(shapes).map(([form, meaning]) => line(form, outline(form), form, meaning)),
      line(null, outline(null), "Arch", "no form is recorded"),
    ] },
    { of: "support", title: "Corner: the best bound so far", lines: [
      line("lean", sign("lean"), "Tick", "a bound is reported as checked in Lean"),
      line("checked", sign("checked"), "Dot", "a bound is published, or checked by a second reader"),
      line("draft", sign("draft"), "Ring", "only drafts, claims or announcements"),
      line("open", sign("open"), "Nothing", "no bound is proved or claimed here"),
    ] },
    { of: "scale", title: "Right edge: its bar on the map", lines: [
      line("bar", ruler({ top: .2, bottom: .75 }), "Bar", "from the upper to the lower bound, strongest at the top"),
      line("point", ruler({ top: .45, bottom: .45 }), "Point", "both bounds are close to one level"),
      line("cap", ruler({ top: .45, bottom: null }), "Cap", "an upper bound only"),
      line("none", ruler(null), "Bare line", "no place on the map"),
    ] },
    { of: "origin", title: "Filling: whose it is", lines: [
      line("ours", outline("Pi^0_2", { solid: true }), "Solid", "from this project"),
      line("literature", outline("Pi^0_2"), "Open", "from the literature"),
    ] },
    { of: "kind", title: "Grey and broken: a model fragment", lines: [
      line("fragment", [outline("Pi^0_2", { solid: true, broken: true }), outline("Pi^0_1", { broken: true })], "", "it asks for finite pieces of a model, or codes truth or proofs; all others are combinatorial statements"),
    ] },
    ...(sparkInUse ? [{ of: "beautiful", title: "White spark", lines: [
      line(true, glyph({ kind: "statement", origin: "ours", support: "open", form: "Pi^0_2", beautiful: true }, 19), "", "recorded as especially simple and beautiful; the record gives the reason"),
    ] }] : []),
  ];
}
export const glyphNote = "“Drawn from” follows the first line that leads to an entry under Origins, back to a cardinal or a theory. It is not a bound. The corner does not say that the exact strength is known.";
