// The list of the project's own principles: name and bounds, in the order of their strength.
// Written by Claude (claude-opus-5-6), 1 January 2027.
import { $, chart, div, el, hash, ids, labels, prefs, select, state, title } from "./core.js";
import { classButtons, evidenceButtons, nothingLeft } from "./bar.js";
import { consequence, ofClass, ticked } from "./layout.js";
import { principles, rows } from "../data/catalog.js";
import { glyph } from "./art.js";
import { classTag, leanTag } from "./record.js";

const project = principles.filter((p) => !p.status);
const level = new Map(rows.map((r, i) => [r.id, i]));
const sorts = { upper: "Upper bound", lower: "Lower bound", name: "Name" };
// What stands before the name of the theory at the lower end.
export const implied = {
  Con: "consistency of ", "R₁": "Σ₁ reflection of ", "R₂": "Π⁰₂ reflection of ", "⊬": "not provable in ",
};

const visible = (p) => p.ranges.filter((r) => state.enabled.includes(r.kind));
// Two entries with the same key have the same ends, for each kind of evidence that is shown.
const span = (p) => JSON.stringify(visible(p).map((r) => [r.kind, r.top, r.bottom, consequence(p, r)]));

// The first range shown places the entry: the one on paper, if the filters leave it.
// An entry without the end that is asked for comes last in both directions. Entries with the same ends stay together.
function sorted(by) {
  const shown = project.filter((p) => visible(p).length && ofClass(p, state.classes));
  if (by === "name") return shown.sort((a, b) => a.name.localeCompare(b.name));
  const ends = by === "upper" ? ["top", "bottom"] : ["bottom", "top"];
  const first = new Map();
  for (const p of shown) if (!first.has(span(p))) first.set(span(p), first.size);
  return shown.sort((a, b) => {
    for (const end of ends) {
      const [x, y] = [a, b].map((p) => level.get(visible(p)[0][end]) ?? Infinity);
      if (x === y) continue;
      if (x === Infinity || y === Infinity) return x - y;
      return state.reverse ? y - x : x - y;
    }
    return first.get(span(a)) - first.get(span(b));
  });
}

// On cards each bound has its label. In the table the heads of the columns say it, and list.css hides the label.
function cell(cls, label, text, side, draft) {
  const box = el("span", cls);
  box.append(el("span", "listLabel", label), el("span", "", text));
  if (side) box.append(el("small", "", " off scale"));
  if (draft) box.append(el("small", "listDraft", " draft"));
  return box;
}
function range(p, r) {
  const line = el("span", "listRange " + r.kind), kind = el("span", "listKind", labels[r.kind]);
  kind.prepend(el("i", "key"));
  line.append(kind);
  if (r.kind === "goal") {
    line.append(cell("listGoal", "Question ", r.upper));
    return line;
  }
  // An end without a tick on the map rests on a draft. The checks compare this with the records.
  const draft = (end) => r.kind === "paper" && !ticked(r, end);
  const lower = r.bottom
    ? (implied[consequence(p, r)] ?? "") + title(r.bottom) + (r.conditional ? " (conditional)" : "")
    : r.lower
    ? "not on this scale"
    : "none recorded";
  line.append(
    cell("listUpper", "Upper bound ", title(r.top), ids[r.top].side, draft("upper")),
    cell("listLower" + (r.bottom ? "" : " none"), "Lower bound ", lower, ids[r.bottom]?.side, !!r.bottom && draft("lower")),
  );
  return line;
}
function entry(p, twin) {
  const selected = p.id === state.id;
  const a = el("a", "listed" + (selected ? " active" : ""));
  a.href = hash({ ...state, id: p.id, tab: "bounds" });
  a.dataset.entry = p.id;
  a.onclick = (event) => {
    if (event && (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey)) return;
    event?.preventDefault();
    select(p.id);
  };
  if (selected) a.setAttribute("aria-current", "true");
  const name = el("span", "listName"), ranges = el("span", "listRanges");
  name.append(glyph(p.features, 27), el("small", "listCode", p.id), el("strong", "", p.name), ...classTag(p.id), ...leanTag(p.id));
  ranges.append(...visible(p).map((r) => range(p, r)));
  if (twin) ranges.append(el("span", "listTwin", "same range as " + twin.name));
  a.append(name, ranges);
  return a;
}

export function projectList() {
  const more = el("a", "", "Principles from the literature");
  more.href = "#literature";
  const line = el("p", "listMore"), count = el("span");
  line.append(count, more, el("span", "", ". “Draft” marks a written argument that is not fully checked, or that rests on other drafts."));
  const head = div("listHead"), body = div("listBody");
  head.setAttribute("aria-hidden", "true");
  const ends = el("span", "listRange");
  ends.append(...["Evidence", "Upper bound", "Lower bound"].map((name) => el("span", "", name)));
  head.append(el("span", "", "Principle"), ends);
  chart.append(line, head, body);

  const order = el("select", "scope listOrder");
  order.setAttribute("aria-label", "Order of the list");
  for (const [key, label] of Object.entries(sorts)) {
    const option = el("option", "", "By " + label.toLowerCase());
    option.value = key;
    order.append(option);
  }
  order.value = Object.hasOwn(sorts, prefs.getItem("listOrder") ?? "") ? prefs.getItem("listOrder") : "upper";
  function draw() {
    const shown = sorted(order.value), flip = $("#flip");
    // The direction is about strength, and names have none.
    flip.hidden = order.value === "name";
    flip.style.display = flip.hidden ? "none" : "";
    count.textContent = (shown.length < project.length ? shown.length + " of " : "") + project.length + " principles. ";
    let twin;
    body.replaceChildren(...shown.map((p) => {
      const same = twin && span(twin) === span(p);
      if (!same) twin = p;
      return entry(p, same && twin);
    }));
  }
  order.onchange = () => {
    prefs.setItem("listOrder", order.value);
    draw();
    chart.scrollTop = 0;
  };
  $("#layers").append(order);
  evidenceButtons();
  classButtons(project);
  draw();
  if (!body.children.length) body.append(nothingLeft());
}
