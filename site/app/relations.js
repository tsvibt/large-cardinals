// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
import { rows } from "../data/catalog.js";
import { closure } from "./inference.js";

export const kinds = { direct: "Implies", rank: "Class-many in Vκ", ambient: "Class-many in V" };
export const relations = closure;
const byId = Object.fromEntries(rows.map((r) => [r.id, r]));

// The rail is a summary. Prefer explicit steps, but bridge folded intermediates
// using actual proof paths. Only the full explorer lists all conclusions.
export function visibleEdges(shown, enabled) {
  const index = new Map(shown.map((x, i) => [x.id, i]));
  const candidates = relations.filter((e) =>
    enabled.includes(e.kind) && index.has(e.from) && index.has(e.to) &&
    e.path.slice(0, -1).every((step) => !index.has(step.to))
  ).map((e) => ({ ...e, a: index.get(e.from), b: index.get(e.to) }));
  const span = (e) => Math.abs(e.b - e.a);
  candidates.sort((x, y) =>
    x.kind.localeCompare(y.kind) || Number(y.archived) - Number(x.archived) ||
    (x.kind === "ambient" && y.kind === "ambient" ? x.path.length - y.path.length : 0) ||
    span(x) - span(y) || x.path.length - y.path.length
  );
  const picked = [];
  for (const edge of candidates) {
    const same = picked.filter((e) => e.kind === edge.kind);
    if (
      same.some((e) => e.from === edge.from) &&
      !(edge.from === "swclass" && edge.kind === "ambient" && ["w", "strong"].includes(edge.to))
    ) continue;
    const occupied = same.filter((e) =>
      Math.max(e.a, e.b) > Math.min(edge.a, edge.b) && Math.min(e.a, e.b) < Math.max(edge.a, edge.b)
    );
    let channel = 0;
    while (occupied.some((e) => e.channel === channel)) channel++;
    if (channel > 2) continue;
    picked.push({ ...edge, channel });
  }
  return picked;
}

function svg(tag, attrs, parent) {
  const e = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  parent?.append(e);
  return e;
}
export function rail(shown, enabled, selected, show, mark) {
  const edges = visibleEdges(shown, enabled);
  const canvas = svg("svg", {
    viewBox: "0 0 82 " + shown.length * 25,
    preserveAspectRatio: "none",
    class: "rail",
  });
  for (const e of edges) {
    const dir = Math.sign(e.b - e.a), x = { direct: 79, rank: 51, ambient: 24 }[e.kind];
    const y = e.a * 25 + 12.5 + dir * 4, end = e.b * 25 + 12.5 - dir * 4;
    const w = 12 + e.channel * 5;
    const d = "M" + x + " " + y + " H" + (x - w + 7) + " q-7 0 -7 " + 7 * dir + " V" + (end - dir * 7) +
      " q0 " + 7 * dir + " 7 " + 7 * dir + " H" + (x - 4);
    const hint = byId[e.from].name + " → " + byId[e.to].name + "\n" +
      e.label + (e.path.length > 1 ? " · " + e.path.length + " steps" : "");
    const g = svg("g", {
      class: "edge " + e.kind + ([e.from, e.to].includes(selected) ? " connected" : ""),
      role: "button",
      tabindex: 0,
      "aria-label": hint,
      "data-hint": hint,
    }, canvas);
    svg("path", { d, class: "arc" }, g);
    svg("circle", { cx: x, cy: y, r: 1.9 }, g);
    svg("path", { d: "M" + (x - 6) + " " + (end - 3.4) + " l6.7 3.4 -6.7 3.4 Z" }, g);
    svg("path", { d, class: "hit" }, g);
    g.onpointerenter = () => mark(e, true);
    g.onpointerleave = () => mark(e, false);
    g.onclick = () => show(e);
    g.onkeydown = (ev) => {
      if (ev.key === "Enter" || ev.key === " ") {
        ev.preventDefault();
        show(e);
      }
    };
  }
  return canvas;
}
