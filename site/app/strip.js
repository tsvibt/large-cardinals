// The strip over the chart on narrow screens: the selected entry in one or two sentences, and the way to its panel.
// From 1031 px up the panel is beside the chart, and strip.css hides the strip.
// Written by Claude (claude-opus-5-6), 1 January 2027.
import { $, badge, detail, el, ids, literatureTag, state, title } from "./core.js";
import { consequence } from "./layout.js";

const evidence = { paper: "On paper: ", lean: "In Lean: ", goal: "Open question: " };
const exactly = { Con: "the consistency of ", "R₁": "Σ₁ reflection of ", "R₂": "Π⁰₂ reflection of " };

// From the lower end to the upper end, in words.
export function between(p, r) {
  const top = title(r.top), tag = consequence(p, r);
  if (r.exact) return "equivalent to " + (exactly[tag] ?? "") + top;
  if (!r.bottom) return "upper bound only, " + top;
  if (r.top === r.bottom) return top;
  const ends = tag === "⊬"
    ? "not provable in " + title(r.bottom) + ", proved from " + top
    : title(r.bottom) + " to " + top;
  return ends + (r.conditional ? " (lower end conditional)" : "");
}
function bounds(p) {
  if (!p.ranges.length) return [el("span", "", "No strength assigned.")];
  // The same bars as on the map.
  const shown = p.ranges.filter((r) => state.view !== "map" || state.enabled.includes(r.kind));
  if (!shown.length) return [el("span", "", "The filters hide its evidence.")];
  return shown.map((r) => {
    const line = el("span", "stripRange " + r.kind), name = el("b", "", evidence[r.kind]);
    name.prepend(el("i", "key"));
    line.append(name, el("span", "", between(p, r) + "."));
    return line;
  });
}

export function strip() {
  const item = ids[state.id], text = $("#stripText");
  const parts = [el("strong", "", (item.shape ? item.id + " · " : "") + item.name + ".")];
  if (item.shape) {
    if (item.status) {
      parts.unshift(literatureTag());
      parts.push(badge(item.status));
      if (["issue", "conjecture"].includes(item.extra?.status) && item.extra.status !== item.status) {
        parts.push(badge(item.extra.status));
      }
    }
    parts.push(...bounds(item));
  } else parts.push(el("span", "", item.definition));
  // A definition can be long. The panel has all of it.
  text.className = item.shape ? "" : "short";
  text.replaceChildren(...parts.flatMap((part) => [part, " "]));
}

$("#stripDetails").onclick = () => {
  detail.scrollIntoView({ block: "start" });
  detail.focus({ preventScroll: true });
};
