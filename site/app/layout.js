// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
import { origins, principles, rows } from "../data/catalog.js";
import { alwaysShown, projectConsequences } from "../data/details.js";
import { projectVariants, reviewIds } from "../data/literature.js";

// A fold never replaces a mathematical endpoint by a nearby cardinal.
const anchors = new Set([
  ...alwaysShown,
  ...principles.flatMap((p) => p.ranges.flatMap((r) => [r.top, r.bottom])),
]);
// For the glyphs: the families of cardinals, and the theories below them, in eight groups.
const notions = {
  rank: ["I3"], huge: ["h"], vopenka: ["v", "e", "s"], woodin: ["ss", "w", "strong"], measurable: ["m", "ram", "erd"],
  subtle: ["ine", "wc"], mahlo: ["ma", "i"], arithmetic: ["base", "atr", "aca", "pa", "is1"],
};
const notionOf = new Map(Object.entries(notions).flatMap(([name, list]) => list.map((family) => [family, name])));
const familyOf = new Map(rows.map((r) => [r.id, r.family]));
// Words under Origins that are no entry, with the family that they belong to.
const ideas = { "Embedding application": "I3" };
// The group that a principle was drawn from: back along Origins, by the first line that leads to an entry, until a
// landmark comes. null if none does.
export function drawnFrom(id, seen = []) {
  const family = familyOf.get(id) ?? ideas[id];
  if (family) return notionOf.get(family) ?? null;
  for (const [from, to] of origins) {
    const found = to === id && !seen.includes(from) && drawnFrom(from, [...seen, id]);
    if (found) return found;
  }
  return null;
}
// The ends of the first bar of a principle that is no open question, as shares of the scale from 0, the strongest family,
// to 1. null without a bar, and without a lower end.
const order = [...new Set(rows.map((r) => r.family))];
const share = (id) => id ? order.indexOf(familyOf.get(id)) / (order.length - 1) : null;
export function onScale(p) {
  const r = p.ranges.find((x) => x.kind !== "goal");
  return r ? { top: share(r.top), bottom: share(r.bottom) } : null;
}
export const secondary = (r) => r.id !== r.family && !anchors.has(r.id);
export const families = Object.fromEntries(
  rows.filter((r) => r.id === r.family)
    .map((r) => [r.id, rows.filter((x) => x.family === r.id && secondary(x))]).filter(([, members]) =>
      members.length
    ),
);
export const groups = Object.keys(families);
export function inScope(p, scope) {
  if (scope === "review") return reviewIds.has(p.id) || projectVariants.includes(p.id);
  return scope === "literature" ? Boolean(p.status) : scope === "project" ? !p.status : true;
}

// The filter by the class of the statement. `form` is the class, or "none". Without a filter every class is shown.
export const formOf = (p) => p.features?.form ?? "none";
export const ofClass = (p, classes) => !classes || classes.includes(formOf(p));

// Use the same consequence for drawing the lower pin and comparing tracks.
export function consequence(p, r) {
  if (!r.bottom || (r.top === r.bottom && !r.exact)) return null;
  return r.tag ?? projectConsequences[p.id] ?? null;
}
// Whether the bound at one end of a bar, "upper" or "lower", is checked. The data says so, in agreement with the records.
export const ticked = (r, side) => r.checked === side || r.checked === "both";
function displayKey(p, ranges) {
  // The book tab separates literature from project work. Within each source
  // compare the actual landmarks, even if nearby rows have been folded.
  return JSON.stringify([Boolean(p.status), ranges.map((r) => [
    r.kind, r.top, r.bottom, consequence(p, r), !!r.exact, !!r.conditional, ticked(r, "upper"), ticked(r, "lower"),
  ])]);
}
export function arrange(state) {
  const shown = rows.filter((r) => !secondary(r) || state.open.includes(r.family));
  const index = new Map(shown.map((r, i) => [r.id, i]));
  if (state.reverse) shown.reverse();
  const pos = (id) => state.reverse ? shown.length - 1 - index.get(id) : index.get(id);
  const items = [];
  const byDisplay = new Map();
  for (const p of principles) {
    if (!inScope(p, state.scope) || !ofClass(p, state.classes)) continue;
    const ranges = p.ranges.filter((r) => state.enabled.includes(r.kind));
    if (!ranges.length) continue;
    const key = displayKey(p, ranges);
    if (byDisplay.has(key)) {
      byDisplay.get(key).members.push(p);
      continue;
    }
    const paper = p.ranges.find((r) => r.kind === "paper");
    const width = paper?.bottom ? index.get(paper.bottom) - index.get(paper.top) : Infinity;
    const points = ranges.flatMap((r) => [pos(r.top), pos(r.bottom || r.top)]);
    const item = { p, members: [p], ranges, width, first: Math.min(...points), last: Math.max(...points) };
    items.push(item);
    byDisplay.set(key, item);
  }
  items.sort((a, b) => a.width - b.width);
  // Pack ties (especially single-row calibrations) without putting a wider
  // paper result before a narrower one. First/last swap under reversal.
  const lanes = [];
  let start = 0;
  for (const item of items) {
    if (lanes.length && lanes.at(-1).at(-1).width !== item.width) start = lanes.length - 1;
    const lane = lanes.slice(start).find((lane) =>
      Number.isFinite(lane[0].width) === Number.isFinite(item.width) &&
      lane.every((other) => {
        // Allow the gold source tab to clear the adjacent pin and its
        // consequence label in both directions, including after a flip.
        const gap = item.p.status || other.p.status ? 2 : 1;
        return item.last + gap < other.first || item.first > other.last + gap;
      })
    );
    if (lane) lane.push(item);
    else lanes.push([item]);
  }
  return { shown, lanes, pos };
}
