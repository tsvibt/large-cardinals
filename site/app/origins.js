// The origins of each principle.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { button, chart, div, el, ids, link, node, reference, state, title } from "./core.js";
import { note } from "./dialogs.js";
import { origins, references } from "../data/catalog.js";

export function originList() {
  listIntro("Origins", "An arrow goes from an idea to what was made from it. It is not an implication.");
  selectedFirst(origins, ([from, to, label, explanation, key]) => {
    const line = div("tree" + ([from, to].includes(state.id) ? " active" : ""));
    line.append(node(from), div("arrow", label), node(to));
    const ref = !references[key]
      ? button(explanation + " ↗", () => note(key))
      : reference(key)
      ? link(explanation, reference(key)[1])
      : el("span", "", explanation);
    ref.className = "note";
    line.append(ref);
    return line;
  });
}

// A heading and one sentence at the top of a list of arrows.
export function listIntro(name, sentence) {
  const intro = div("listIntro");
  intro.append(el("h2", "", name), el("p", "", sentence));
  chart.append(intro);
}
// Draw the lines that begin or end at the selected entry first, under their own heading, then all others.
export function selectedFirst(lines, draw) {
  const about = lines.filter(([from, to]) => [from, to].includes(state.id));
  const others = lines.filter((line) => !about.includes(line));
  if (about.length) chart.append(el("h3", "litTopic", "About " + (ids[state.id].shape ? state.id : title(state.id))));
  chart.append(...about.map(draw));
  if (about.length && others.length) chart.append(el("h3", "litTopic", "All others"));
  chart.append(...others.map(draw));
}
