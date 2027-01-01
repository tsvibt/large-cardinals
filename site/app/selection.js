// The panel for the selected entry. principle.js draws that of a principle, and this file that of a landmark.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { $, button, detail, div, el, explore, ids, prefs, select, state, title } from "./core.js";
import { refs } from "./dialogs.js";
import { edgeInfo } from "./implications.js";
import { conclusions } from "./inference.js";
import { kinds, relations } from "./relations.js";
import { principles, rows } from "../data/catalog.js";
import { installPanels } from "./panels.js";
import { leave, principle } from "./principle.js";

let parentPanel = detail;
function block(name, txt, cls = "") {
  const d = div("block " + cls);
  if (name) d.append(el("h3", "", name));
  if (txt) d.append(el("p", "", txt));
  parentPanel.append(d);
  return d;
}
function jump(d, id, subtitle) {
  const b = button("", () => select(id), "jump");
  b.append(el("span", "", title(id)), el("small", "", subtitle + " ›"));
  d.append(b);
}
function cardinal(r) {
  const d = block("Definition", r.definition);
  d.append(
    el("h3", "", ["base", "pa"].includes(r.id) ? "Interpretation" : "Reflection and implications"),
    el("p", "", r.reflection),
    refs(r.refs),
  );
  parentPanel = div("relatedPanel");
  detail.querySelector(".columns").append(parentPanel);
  const incoming = rows.filter((x) => x.links.some(([to]) => to === r.id));
  const results = conclusions.get(r.id);
  const previous = relations.filter((e) => e.to === r.id);
  if (results.length || previous.length) {
    const box = block("Computed implications");
    const actions = div("related");
    if (results.length) {
      actions.append(button("From here · " + results.length, () => explore(r.id, "from"), "small"));
    }
    if (previous.length) {
      actions.append(button("To here · " + previous.length, () => explore(r.id, "to"), "small"));
    }
    box.append(actions);
    for (const kind of ["ambient", "rank", "direct"]) {
      const edges = results.filter((e) => e.kind === kind && !ids[e.to].classMember);
      if (!edges.length) continue;
      const first = edges.sort((a, b) => rows.indexOf(ids[a.to]) - rows.indexOf(ids[b.to]))[0];
      const b = button("", () => edgeInfo(first), "jump proofKind " + kind);
      b.append(el("span", "", kinds[kind]), el("small", "", title(first.to) + " ›"));
      box.append(b);
    }
  }
  const links = r.links.length || incoming.length ? block("Catalogue links") : null;
  for (const [to, label] of r.links) jump(links, to, label);
  for (const x of rows) {
    for (const [to, label] of x.links) if (to === r.id) jump(links, x.id, "From · " + label);
  }
  const family = rows.filter((x) => x.family === r.family && x.id !== r.id);
  if (family.length) {
    const box = block("Related hypotheses");
    for (const x of family) jump(box, x.id, x.hint);
  }
  const hits = principles.filter((p) => p.ranges.some((b) => [b.top, b.bottom].includes(r.id)));
  if (hits.length) {
    const h = block("Principles with a pin here");
    for (const p of hits) jump(h, p.id, p.id);
  }
}
export function inspect() {
  const item = ids[state.id];
  if (item.shape) return principle(item);
  leave();
  detail.replaceChildren();
  parentPanel = detail;
  const hero = block("", "", "hero");
  const top = div("flex"), name = div();
  if (item.side) name.append(div("eyebrow", "↝  Off scale"));
  name.append(el("h2", "", item.name));
  top.append(name);
  hero.append(top);
  hero.append(button(state.view === "map" ? "↑ Back to map" : "↑ Back to list", () => {
    $("#workspace").scrollIntoView();
    $("#stripDetails").focus({ preventScroll: true });
  }, "small return"));
  const columns = div("columns definition"), facts = div("facts"), divider = div("splitter");
  parentPanel = facts;
  columns.append(facts, divider);
  detail.append(columns);
  cardinal(item);
  facts.id = "facts";
  divider.setAttribute("aria-controls", "facts");
  divider.setAttribute("aria-label", "Definition width");
  installPanels(columns, prefs, "selectionWidths", [280, 280]);
  detail.scrollTop = 0;
}
