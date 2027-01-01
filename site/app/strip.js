// The strip over the chart on narrow screens: the name and the bounds of the selected entry, and the way to its panel.
// A press anywhere on the strip does what its button does.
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
  }
  text.replaceChildren(...parts.flatMap((part) => [part, " "]));
}

// To the top of the panel, which has the name and the way back, with the definition under them. Where they would fill more
// than half of a low screen, to the definition itself.
$("#strip").onclick = (event) => {
  const marked = getSelection();
  // The end of a drag that selected some of the text is not a press.
  if (!event.target.closest("button") && !marked.isCollapsed && $("#strip").contains(marked.anchorNode)) return;
  const body = detail.querySelector(".principleBody, .facts");
  const low = body && body.getBoundingClientRect().top - detail.getBoundingClientRect().top > innerHeight / 2;
  (low ? body : detail).scrollIntoView({ block: "start" });
  detail.focus({ preventScroll: true });
};
