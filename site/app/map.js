// The strength map: cardinals, arrows, principles and their bars.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, arrowKinds, badge, button, chart, content, describe, detail, div, el, go, hint, ids, labels, literatureTag,
  memberLink, prefs, select, sourceName, stacked, state, title, toggleFamily,
} from "./core.js";
import { modal } from "./dialogs.js";
import { edgeButtons } from "./bar.js";
import { edgeInfo } from "./implications.js";
import { rail } from "./relations.js";
import { statusLabels } from "../data/literature.js";
import { arrange, consequence, families, secondary } from "./layout.js";
import { glyph } from "./art.js";
import { pageScale } from "./panels.js";

function track(p, r, at, group) {
  const t = at(r.top), b = r.bottom ? at(r.bottom) : t;
  const text = describe(p) + " · " + sourceName(p) + " · " + (statusLabels[p.status] || labels[r.kind]) +
    "\n" + r.label + "\n" +
    (r.exact ? "⇔ " : "") +
    title(r.top) + (r.bottom && t !== b ? " to " + title(r.bottom) : "") +
    (r.conditional ? " · conditional lower" : "") + (r.review ? "\n" + r.audit : "");
  const node = hint(
    button("", group?.open ?? (() => {
      select(p.id);
      if (stacked()) return; // the strip over the map has the bounds
      setTimeout(() => {
        const item = detail.querySelector(".claim." + r.kind);
        if (item) {
          detail.scrollTop = Math.max(0, item.offsetTop - detail.clientHeight + item.offsetHeight + 12);
        }
      }, 40);
    }), "track " + r.kind),
    group?.overview ?? text,
  );
  if (group) node.setAttribute("aria-haspopup", "dialog");
  function pin(pos, type) {
    const dot = el("i", "pin " + type);
    dot.style.top = pos + "%";
    node.append(dot);
  }
  if (t !== b) {
    const stem = el("i", "stem");
    stem.style.top = Math.min(t, b) + "%";
    stem.style.height = Math.abs(t - b) + "%";
    node.append(stem);
    pin(b, r.conditional ? "conditional" : r.review ? "review" : "");
    const label = consequence(p, r);
    if (
      label &&
      p.ranges.find((x) => x.bottom === r.bottom && state.enabled.includes(x.kind)) === r
    ) {
      const tag = el("span", "consequence", label);
      tag.style.top = b + "%";
      node.append(tag);
    }
  }
  pin(t, !r.bottom ? (r.review ? "solo review" : "solo") : r.exact ? "exact" : r.review ? "review" : "");
  return node;
}

function visibleRanges(p) {
  return p.ranges.filter((r) => state.enabled.includes(r.kind));
}
function groupLabel(p) {
  return visibleRanges(p).map((r) => {
    const tag = consequence(p, r);
    if (r.exact) return tag + " · " + title(r.top);
    if (!r.bottom) return "Upper only · " + title(r.top);
    if (r.top === r.bottom) return title(r.top);
    const lower = tag ? tag + "(" + title(r.bottom) + ")" : title(r.bottom);
    return title(r.top) + " – " + lower + (r.conditional ? " · conditional lower" : "");
  }).join(" / ");
}
const memberClass = (p) => p.status ? "lit-" + p.status : "projectGroup";
const memberReport = (p) => visibleRanges(p).map((r) => r.label).join(" · ");
function groupList(members, label) {
  modal(label, "groupList");
  for (const p of members) {
    const row = memberLink(p, "groupEntry " + memberClass(p), "bounds");
    const text = el("span");
    text.append(el("strong", "", describe(p)), el("small", "", memberReport(p)));
    const status = div("entryStatus");
    if (p.status) {
      status.append(badge(p.status));
      if (["issue", "conjecture"].includes(p.extra?.status)) status.append(badge(p.extra.status));
    } else {
      for (const r of visibleRanges(p)) {
        const evidence = el("span", r.kind, labels[r.kind]);
        evidence.prepend(el("i", "key"));
        status.append(evidence);
      }
    }
    row.append(glyph(p.shape, 29), text, status);
    content.append(row);
  }
}
function groupHead(members, current) {
  const first = members[0], range = visibleRanges(first)[0];
  const label = groupLabel(first);
  const open = () => groupList(members, label);
  const overview = label + " · " + members.length + " entries\n" +
    members.map((p) => describe(p) + " · " + (statusLabels[p.status] || sourceName(p)) +
      (p.extra?.status === "conjecture" ? " + conjecture" : "")).join("\n");
  const statuses = new Set(members.map((p) => p.status));
  const frame = statuses.size === 1 ? memberClass(first) : "lit-mixed";
  const head = hint(button("", open, "head groupHead " + frame + (current ? " active" : "")), overview);
  head.dataset.members = members.map((p) => p.id).join(" ");
  head.setAttribute("aria-haspopup", "dialog");
  if (members.some((p) => p.extra?.status === "issue")) head.classList.add("hasIssue");
  else if (members.some((p) => p.extra?.status === "conjecture")) head.classList.add("hasConjecture");
  head.append(
    el("span", "", current?.id || (range.exact && consequence(first, range)) || first.id),
    el("span", "groupCount", "×" + members.length),
  );
  if (first.status) head.append(literatureTag());
  return { head, open, overview };
}

export function memberNav(members) {
  const links = div("memberNav");
  links.append(el("span", "", groupLabel(members[0])));
  for (const p of members) {
    const link = memberLink(p, "memberId " + memberClass(p), state.tab);
    link.textContent = p.id;
    links.append(hint(link, describe(p) + "\n" + memberReport(p) + " · " + (statusLabels[p.status] || sourceName(p))));
  }
  return links;
}

function singleHead(p) {
  const head = hint(
    button("", () => select(p.id), "head" + (p.id === state.id ? " active" : "")),
    describe(p) + " · " + sourceName(p) +
      (p.status ? " · " + statusLabels[p.status] + "\n" + p.by : "") + "\n" + p.summary,
  );
  if (p.status) head.classList.add("lit-" + p.status);
  if (p.extra?.status === "issue") {
    head.classList.add("hasIssue");
    hint(head, head.dataset.hint + "\nIssue in text · " + p.extra.title);
  }
  if (p.extra?.status === "conjecture") {
    head.classList.add("hasConjecture");
    hint(head, head.dataset.hint + "\nAlso includes a conjecture");
  }
  head.append(glyph(p.shape, 29), el("span", "", p.id));
  if (p.status) head.append(literatureTag());
  return head;
}

// Where the selected entry is, and the part of the chart in which it can be seen: right of the name column, and below
// the strip where that lies over the chart.
function sight() {
  const current = chart.querySelector(".head.active,.row.active,.tree.active,.rel.active,.report.active,.listed.active");
  if (!current) return null;
  const box = chart.getBoundingClientRect(), rect = current.getBoundingClientRect(), scale = pageScale();
  const whole = current.closest(".interval")?.getBoundingClientRect() ?? rect; // the bars, as wide as the column
  const axis = current.classList.contains("head") && chart.querySelector(".axis");
  const view = {
    left: axis ? axis.getBoundingClientRect().right : box.left,
    right: box.left + chart.clientWidth * scale,
    top: box.top,
    bottom: box.top + chart.clientHeight * scale,
  };
  if (stacked()) {
    const top = Math.max(view.top, $("#strip").getBoundingClientRect().bottom);
    const bottom = Math.min(view.bottom, globalThis.innerHeight);
    // With little of the chart on screen, the page is about to move there.
    if (bottom - top > 150) Object.assign(view, { top, bottom });
  }
  return { current, rect, whole, view, scale };
}
const beside = ({ whole, view }) => whole.left < view.left - 1 || whole.right > view.right + 1;
export function selectedInView() {
  const at = sight();
  return !!at && !beside(at) && at.whole.bottom > at.view.top && at.whole.top < at.view.bottom;
}
// Scroll the chart until the column of the selected entry is in view, and its label. Something that was pressed on
// the map stays at its height while any of it can be seen.
export function showSelected({ pressed = false, upright = true } = {}) {
  const at = sight();
  if (!at) return;
  const { current, rect, whole, view, scale } = at;
  if (beside(at)) {
    chart.scrollLeft += whole.left < view.left
      ? (whole.left - view.left) / scale - 12
      : (whole.right - view.right) / scale + 12;
  }
  const away = pressed
    ? Math.max(rect.bottom, whole.bottom) < view.top + 12 || Math.min(rect.top, whole.top) > view.bottom - 12
    : rect.top < view.top || rect.bottom > view.bottom;
  if (!upright || !away) return;
  chart.scrollTop += (rect.top - view.top - (view.bottom - view.top) / 3) / scale;
  // The last rows of a chart that goes on below the window: the page has to move as well.
  const below = current.getBoundingClientRect().bottom - view.bottom;
  if (stacked() && below > 0) globalThis.scrollBy(0, below + 12);
}

// On a narrow screen the arrows take room from the entries, so they are off until asked for.
// map.css shows this switch only there. Wider maps always have the arrows.
function arrowSwitch() {
  const show = (on) => {
    $("main").classList.toggle("railed", on);
    b.setAttribute("aria-pressed", on);
  };
  const b = button("Arrows", () => {
    const on = prefs.getItem("rail") !== "on";
    prefs.setItem("rail", on ? "on" : "off");
    show(on);
    if (on && !state.activeArrows.length) go({ activeArrows: arrowKinds });
    showSelected({ pressed: true }); // the name column has just changed its width
  }, "railSwitch");
  b.prepend(el("b", "", "↳"));
  show(prefs.getItem("rail") === "on");
  $("#arrows").append(b);
}

export function map() {
  const { shown, lanes, pos } = arrange(state);
  let selectedGroup;
  $("main").style.setProperty("--tracks", lanes.length);
  const plot = div("plot");
  plot.style.setProperty("--count", lanes.length);
  plot.style.setProperty("--levels", shown.length);
  if (state.reverse) plot.classList.add("reversed");
  const axis = div("axis"), body = div("body");
  const lines = [], bands = [];
  edgeButtons();
  arrowSwitch();
  for (const [i, r] of shown.entries()) {
    const selected = state.id === r.id;
    const extra = secondary(r);
    const group = families[r.id];
    const wrap = div(
      "line" + (extra ? " minor" : "") + (r.side ? " side" : "") + (selected ? " chosen" : ""),
    );
    const row = hint(
      button("", () => select(r.id), "row" + (selected ? " active" : "")),
      r.name + (r.side ? " · off scale" : "") + "\n" + r.definition,
    );
    row.append(el("span", "rowname", r.name));
    if (r.side) row.append(el("span", "branch", "↝"));
    const marks = div("marks");
    for (const range of ids[state.id].ranges || []) {
      if (state.enabled.includes(range.kind) && [range.top, range.bottom].includes(r.id)) {
        const item = el("span", range.kind);
        item.append(el("i", "key"));
        marks.append(item);
      }
    }
    if (marks.children.length) row.append(marks);
    if (group) {
      const open = state.open.includes(r.id);
      const b = hint(
        button((open ? "−" : "+") + group.length, () => toggleFamily(r.id), "foldone"),
        (open ? "Fold " : "Expand ") + r.name + "\n" + group.map((x) => x.name).join(" · "),
      );
      b.setAttribute("aria-expanded", open);
      b.dataset.group = r.id;
      wrap.append(b);
    }
    wrap.prepend(row);
    axis.append(wrap);
    lines.push(wrap);
    const band = div("band" + (selected ? " active" : "") + (r.side ? " side" : ""));
    band.style.top = 100 * i / shown.length + "%";
    wrap.onpointerenter = () => band.classList.add("lit");
    wrap.onpointerleave = () => band.classList.remove("lit");
    body.append(band);
    bands.push(band);
  }
  if (state.activeArrows.length) {
    axis.append(rail(shown, state.activeArrows, state.id, (e) => edgeInfo(e), (e, on) => {
      for (const i of [e.a, e.b]) {
        lines[i].classList.toggle("marked", on);
        bands[i].classList.toggle("lit", on);
      }
    }));
  }
  for (const items of lanes) {
    const lane = div("lane");
    for (const { p, members, ranges, first, last } of items) {
      const current = members.find((m) => m.id === state.id);
      const box = div("interval" + (current ? " active" : ""));
      box.style.top = 100 * first / shown.length + "%";
      box.style.height = 100 * (last - first + 1) / shown.length + "%";
      const group = members.length > 1 ? groupHead(members, current) : null;
      if (group && current) selectedGroup = members;
      const at = (id) => 100 * (pos(id) - first + .5) / (last - first + 1);
      if (state.reverse && ranges.some((r) => consequence(p, r) && !r.exact && pos(r.bottom) === first)) {
        box.classList.add("tagAbove");
      }
      box.append(group?.head ?? singleHead(p));
      for (const r of ranges) box.append(track(p, r, at, group));
      lane.append(box);
    }
    body.append(lane);
  }
  plot.append(axis, body);
  chart.append(plot);
  return selectedGroup;
}
