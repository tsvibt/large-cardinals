// The list of entries from the literature.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, badge, button, chart, controls, div, el, go, hash, ids, matchesStatus, reportFilters, select, state,
  title,
} from "./core.js";
import { refs } from "./dialogs.js";
import { literature, projectVariants, reviewGroups, reviewIds } from "../data/literature.js";
import { glyph } from "./art.js";

const reviewTopics = new Map(reviewGroups.flatMap(([topic, list]) => list.map((id) => [id, topic])));
const reportsFor = (status) => status === "review"
  ? [...reviewIds].map((id) => ids[id])
  : literature.filter((p) => matchesStatus(p, status));

export function libraryView() {
  const reports = reportsFor(state.status);
  const review = state.status === "review";
  const layers = $("#layers");
  for (const [status, label] of Object.entries(reportFilters)) {
    const matches = reportsFor(status);
    const b = button(label + " · " + matches.length, () => {
      const selected = matches.find((p) => p.id === state.id) || matches[0];
      go({ status, id: selected.id, tab: "bounds", scope: status === "review" ? "review" : "all" });
    }, "litFilter lit-" + status);
    b.setAttribute("aria-pressed", status === state.status);
    layers.append(b);
  }
  const info = div("litIntro");
  info.append(
    el("strong", "", reports.length + " of " + literature.length + " reports · " +
      reports.filter((p) => p.ranges.length).length + " on the map"),
    el(
      "p",
      "",
      review
        ? "Five comparisons, related finite tests and checks of the printed rules. Two local variants are under Project."
        : "Status follows the cited version. Filters include secondary claims. Only entries with a stated comparison have a map position.",
    ),
  );
  if (review) {
    const links = refs(["reviewSearch", "reviewIndex"]);
    for (const id of projectVariants) {
      const a = el("a", "pill", id + " · " + title(id) + " ›");
      a.href = hash({ ...state, id, view: "map", tab: "bounds", enabled: controls, scope: "review" });
      links.append(a);
    }
    info.append(links);
  }
  chart.append(info);
  let topic;
  for (const p of reports) {
    const nextTopic = review ? reviewTopics.get(p.id) : p.topic;
    if (topic !== nextTopic) {
      chart.append(el("h3", "litTopic", nextTopic));
      topic = nextTopic;
    }
    const selected = state.id === p.id;
    const b = el("a", "report lit-" + p.status + (selected ? " active" : ""));
    b.href = hash({ ...state, id: p.id, tab: "bounds" });
    b.onclick = (event) => {
      if (event && (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey)) return;
      event?.preventDefault();
      select(p.id);
    };
    if (selected) b.setAttribute("aria-current", "page");
    const icon = el("span", "reportIcon");
    icon.append(glyph(p.shape, 33), el("b", "", p.id));
    const main = el("span", "reportMain"), line = el("span", "reportTitle");
    line.append(el("strong", "", p.name), badge(p.status));
    if (p.extra && p.extra.status !== p.status) line.append(badge(p.extra.status));
    const r = p.ranges[0];
    const placement = !r
      ? (p.status === "issue" && p.extra ? "Unplaced · " + p.extra.title : "Unplaced")
      : r.exact
      ? "⇔ " + r.tag + " · " + title(r.top)
      : "Upper · " + title(r.top) + (r.bottom
        ? "    /    " + (r.conditional ? "Conditional " : "") +
          (r.tag === "⊬" ? "Unprovable in" : r.tag) + " · " + title(r.bottom)
        : " only");
    main.append(
      line,
      el("span", "byline", p.by),
      el("span", "reportSummary", p.summary),
      el("span", "placement", placement),
    );
    b.append(icon, main);
    chart.append(b);
  }
  $("#legend").append(
    el("span", "", "R₁  Σ₁ soundness   ·   Con  Consistency   ·   ⊬  Unprovable in the lower theory"),
  );
}
