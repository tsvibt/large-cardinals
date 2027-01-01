// The origins of each principle.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { button, chart, div, el, link, node, reference, state } from "./core.js";
import { note } from "./dialogs.js";
import { origins, references } from "../data/catalog.js";

export function originList() {
  for (const [from, to, label, explanation, key] of origins) {
    const line = div("tree" + ([from, to].includes(state.id) ? " active" : ""));
    line.append(node(from), div("arrow", label), node(to));
    const ref = !references[key]
      ? button(explanation + " ↗", () => note(key))
      : reference(key)
      ? link(explanation, reference(key)[1])
      : el("span", "", explanation);
    ref.className = "note";
    line.append(ref);
    chart.append(line);
  }
}
