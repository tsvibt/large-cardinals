// The panel for the selected entry.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, badge, button, controls, detail, div, el, explore, go, ids, labels, literatureTag, openReports, prefs,
  select, sourceName, state, tabs, title,
} from "./core.js";
import { refs } from "./dialogs.js";
import { memberNav } from "./map.js";
import { edgeInfo } from "./implications.js";
import { conclusions } from "./inference.js";
import { comparisons, moreSources, notes } from "../data/details.js";
import { kinds, relations } from "./relations.js";
import { statusLabels } from "../data/literature.js";
import { origins, principles, rows } from "../data/catalog.js";
import { glyph } from "./art.js";
import { installPanels } from "./panels.js";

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
function claim(r, p) {
  const d = block(r.label, "", "claim " + r.kind);
  const l = div("eyebrow", statusLabels[p.status] || labels[r.kind]);
  l.prepend(el("i", "key"));
  d.prepend(l);
  for (const [id, txt, side] of [[r.top, r.upper, "Upper"], [r.bottom, r.lower, "Lower"]]) {
    if (!txt) continue;
    const line = div("end");
    const name = (r.kind === "goal"
      ? "Open"
      : r.exact
      ? (r.tag ? (side === "Upper" ? "From " : "Gives ") + r.tag : "⇔")
      : side === "Lower" && r.tag === "⊬"
      ? "Unprovable in"
      : side) +
      (r.conditional && side === "Lower" ? " · conditional" : "");
    line.append(
      id
        ? button(name + " · " + title(id) + " ›", () => select(id))
        : el("strong", "", "Off scale"),
      el("p", "", txt),
    );
    d.append(line);
  }
  const a = div("audit", r.audit);
  a.prepend(el("b", "", r.review ? "✓ Review  ·  " : "Status  ·  "));
  d.append(a, refs(r.refs));
}
function principle(p) {
  const nav = div("subnav");
  for (const tab of tabs) {
    nav.append(
      button(tab[0].toUpperCase() + tab.slice(1), () => go({ tab }), state.tab === tab ? "on" : ""),
    );
  }
  detail.append(nav);
  const columns = div("columns principles");
  const facts = div("facts"), bounds = div("bounds" + (state.tab === "bounds" ? " current" : ""));
  columns.append(facts, div("splitter"), bounds);
  detail.append(columns);
  parentPanel = bounds;
  {
    const visible = p.ranges.filter((r) => state.view !== "map" || state.enabled.includes(r.kind));
    for (const r of visible) claim(r, p);
    if (!p.ranges.length && !p.extra) {
      block("No strength assigned", "No calibration is plotted.").append(refs([p.source]));
    }
    if (p.extra) {
      const a = p.extra;
      const box = block(a.title, a.text);
      box.prepend(badge(a.status));
      box.append(refs(a.refs));
    }
    if (comparisons[p.id]) {
      const links = block("Compare the rules");
      for (const id of comparisons[p.id]) {
        jump(links, id, id + (ids[id].status ? " · Literature" : " · Project"));
      }
    }
    if (visible.length < p.ranges.length) {
      block("", "Some evidence is hidden by the filters.").append(
        button("Show all evidence", () => go({ enabled: controls }), "pill"),
      );
    }
    for (const n of notes[p.id] || []) {
      if (n.needs && !visible.some((r) => r.kind === n.needs)) continue;
      const box = block(n.title, n.text);
      if (n.refs) box.append(refs(n.refs));
      for (const [id, label] of n.links || []) jump(box, id, label);
    }
  }
  const statement = div("statement" + (state.tab === "statement" ? " current" : ""));
  const history = div("history" + (state.tab === "history" ? " current" : ""));
  facts.append(statement, history);
  parentPanel = statement;
  block(p.id === "JI" ? "Countable question" : "Finite question", p.statement).append(
    refs([p.source, ...(moreSources[p.id] || [])]),
  );
  parentPanel = history;
  {
    for (const [from, to, label, txt, key] of origins) {
      if ([from, to].includes(p.id)) {
        const d = block(label, txt);
        d.prepend(div("eyebrow", from + " → " + to));
        d.append(refs([key]));
        const other = from === p.id ? to : from;
        if (ids[other]) jump(d, other, from === p.id ? "Descendant" : "Source");
      }
    }
  }
}
export function inspect(selectedGroup) {
  const item = ids[state.id];
  detail.replaceChildren();
  parentPanel = detail;
  const hero = block("", "", "hero");
  if (selectedGroup) hero.append(memberNav(selectedGroup));
  const top = div("flex"), name = div();

  if (item.shape) {
    const origin = div("eyebrow originLabel", item.id + " · " + sourceName(item));
    if (item.status) origin.prepend(literatureTag());
    name.append(origin);
  } else if (item.side) name.append(div("eyebrow", "↝  Off scale"));
  name.append(el("h2", "", item.name));
  top.append(name);
  if (item.shape) top.append(glyph(item.shape, 54));
  hero.append(top);
  if (item.status) {
    const meta = div("litMeta");
    meta.append(badge(item.status));
    if (item.extra?.status === "issue" && item.status !== "issue") meta.append(badge("issue"));
    meta.append(el("span", "", item.by));
    hero.append(meta);
  }
  if (item.shape) hero.append(el("p", "", item.summary));
  if (item.status) {
    if (state.view !== "literature") {
      hero.append(button("Browse literature ›", () => openReports(state.scope === "review"), "pill"));
    } else if (item.ranges.length) {
      hero.append(
        button(
          "Show on strength map ›",
          () => go({ view: "map", enabled: controls, scope: state.status === "review" ? "review" : "literature" }),
          "pill",
        ),
      );
    }
  }
  hero.append(button(state.view === "map" ? "↑ Back to map" : "↑ Back to list", () => {
    $("#workspace").scrollIntoView();
    $("#stripDetails").focus({ preventScroll: true });
  }, "small return"));
  if (item.shape) principle(item);
  else {
    const columns = div("columns definition");
    parentPanel = div("facts");
    columns.append(parentPanel, div("splitter"));
    detail.append(columns);
    cardinal(item);
  }
  const columns = detail.querySelector(".columns");
  const [facts, divider] = columns.children;
  facts.id = "facts";
  divider.setAttribute("aria-controls", "facts");
  divider.setAttribute("aria-label", item.shape ? "Statement width" : "Definition width");
  installPanels(columns, prefs, "selectionWidths", [280, 280]);
  detail.scrollTop = 0;
}
