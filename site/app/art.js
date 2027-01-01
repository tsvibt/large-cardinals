// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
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
// Nested contour drawings. The model-heavy example has an asymmetric outline.
export function glyph(shape, size = 42) {
  const svg = part("svg", {
    viewBox: "-25 -25 50 50",
    width: size,
    height: size,
    "aria-hidden": true,
    stroke: "currentColor",
    "stroke-linejoin": "round",
    fill: "none",
  });
  const sides = { tri: 3, square: 4, diamond: 4, pent: 5, hex: 6, hex2: 6, oct: 8 }[shape];
  const steps = sides || 128;
  function pt(i, depth) {
    const t = 2 * Math.PI * i / steps;
    let theta = t - Math.PI / 2;
    if (["square", "hex2", "oct"].includes(shape)) theta += Math.PI / steps;
    if (["diamond", "tri", "pent", "oct", "hex2"].includes(shape)) theta += depth * .14;
    let r = (sides === 3 ? 24 : 21) - depth * 2.75;
    if (shape === "wave") r *= .88 + .14 * Math.cos(5 * t + depth * .24);
    if (shape === "wave2") r *= .88 + .14 * Math.sin(7 * t - depth * .22);
    if (shape === "petal") r *= .89 + .1 * Math.sin(4 * t + depth * .3);
    if (shape === "lump") {
      r *= .84 + .15 * Math.sin(5 * t) + .12 * Math.sin(8 * t + .4) +
        .08 * Math.sin(13 * t - depth * .2);
    }
    return [r * Math.cos(theta), r * Math.sin(theta) + (sides === 3 ? 4 : 0)].map((x) => x.toFixed(2))
      .join(",");
  }
  for (let d = 0; d < 6; d++) {
    const points = Array.from({ length: steps }, (_, i) => pt(i, d)).join(" ");
    part("polygon", {
      points,
      fill: "none",
      stroke: "currentColor",
      opacity: 1 - d * .105,
      "stroke-width": d ? 1.08 : 1.9,
    }, svg);
  }
  if (sides) {
    for (let i = 0; i < steps; i++) {
      part("path", { d: "M" + pt(i, 0) + "L" + pt(i, 5), opacity: .7 }, svg);
    }
  }
  return svg;
}
