// The tabs, the controls above the chart, and the keys.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, arrowKinds, button, controls, div, el, explore, go, hint, ids, labels, literatureTag, openReports, prefs,
  sourceScopes, state, toggleFamily, views,
} from "./core.js";
import { conclusions } from "./inference.js";
import { kinds } from "./relations.js";
import { literature, statusLabels } from "../data/literature.js";
import { groups, inScope } from "./layout.js";
import { principles } from "../data/catalog.js";
import { glyph, icon } from "./art.js";

for (const name of [...views, "find", "help"]) $("#" + name).prepend(icon(name));

for (const view of views) {
  $("#" + view).onclick = () => {
    if (view === "implications") explore(conclusions.has(state.id) ? state.id : "e", "from");
    else if (view === "literature") {
      openReports(state.scope === "review");
    } else {go({
        view,
        ...(view === "map" && ids[state.id].status
          ? {
            id: ids[state.id].ranges.length ? state.id : state.status === "review" ? "GT" : "LT",
            scope: state.status === "review" ? "review" : state.scope,
            enabled: controls,
          }
          : {}),
        ...(state.view === "implications"
          ? { activeArrows: arrowKinds.filter((k) => (prefs.getItem("arrows") ?? "dra").includes(k[0])) }
          : {}),
      });}
  };
}

$("#flip").onclick = () => {
  prefs.setItem("order", state.reverse ? "down" : "up");
  go({ reverse: !state.reverse });
};

function mapKey() {
  const key = $("#mapKey");
  key.replaceChildren();
  key.hidden = state.view !== "map";
  if (key.hidden) return;
  const sourceKey = div("sourceKey");
  const project = el("span", "sourceExample", "Our project");
  const sample = el("span", "plainSample", "F");
  sample.prepend(glyph(ids.F.shape, 20));
  project.prepend(sample);
  const external = el("span", "sourceExample", "From the literature");
  external.prepend(literatureTag());
  sourceKey.append(
    hint(project, "Plain icon · A project entry. The shape suggests how involved the rule is."),
    hint(
      external,
      "Gold book · The principle comes from an external source. Select it for authors and references.",
    ),
  );
  key.append(sourceKey);
  if (state.scope === "project" || !state.enabled.includes("paper")) return;
  const status = div("statusKey");
  status.append(el("span", "keyTitle", "Literature frames"));
  for (
    const [name, explanation] of [
      ["published", "Solid frame · The cited result is published."],
      ["claim", "Dashed frame · A manuscript claims a proof of the displayed bound."],
      ["announced", "Dotted frame · The source announces the result or sketches an argument."],
    ]
  ) status.append(hint(el("span", "badge lit-" + name, statusLabels[name]), explanation));
  if (literature.some((p) => inScope(p, state.scope) && p.ranges.length && p.extra?.status === "conjecture")) {
    const extra = el("span", "sourceExample", "Additional conjecture");
    extra.prepend(el("span", "questionMark", "?"));
    status.append(hint(extra, "A pink question mark flags a separate conjecture. The frame describes the plotted bound."));
  }
  const warning = el("span", "sourceExample", "Issue in text");
  warning.prepend(el("span", "issueMark", "!"));
  status.append(hint(warning, "A gap affects a cited proof step. See the conditional endpoint and the version check."));
  key.append(status);
}
export function toolbar() {
  mapKey();
  const fold = $("#fold");
  fold.hidden = state.view !== "map";
  fold.textContent = state.open.length === groups.length ? "Collapse all" : "Expand all";
  fold.onclick = () => toggleFamily();
  $(".bar").hidden = state.view === "origins";
  const layers = $("#layers");
  layers.replaceChildren();
  for (const v of views) $("#" + v).classList.toggle("on", v === state.view);
  $("#flip").hidden = ["origins", "literature"].includes(state.view);
  $("#flip").style.display = $("#flip").hidden ? "none" : "";
  $("#flip").textContent = state.reverse ? "Weakest first" : "Strongest first";
  $("#flip").prepend(icon("flip"));
  if (state.view !== "map") return;
  const scope = el("select", "scope");
  scope.setAttribute("aria-label", "Sources on the strength map");
  for (const [key, label] of Object.entries(sourceScopes)) {
    const option = el("option", "", label);
    option.value = key;
    scope.append(option);
  }
  scope.value = state.scope;
  scope.onchange = () => {
    const chosen = ids[state.id];
    const id = chosen.shape && !inScope(chosen, scope.value)
      ? (scope.value === "project" ? "F" : scope.value === "review" ? "GT" : "LT")
      : chosen.id;
    go({ scope: scope.value, id, tab: "bounds", enabled: controls });
  };
  layers.append(scope);
  if (state.scope === "literature" || state.scope === "review") {
    const review = state.scope === "review";
    layers.append(button(review ? "Review entries ›" : "All reports ›", () => openReports(review), "exploreTab"));
    return;
  }
  layers.append(el("span", "keyTitle", "Evidence"));
  const evidence = {
    paper: "Blue circles · Written arguments from our project and the literature, including drafts.",
    lean: "Green squares · Lean results reported in the project.",
    goal: "Amber diamonds · Open targets in our project.",
  };
  for (const k of controls) {
    const b = button(labels[k], () => {
      const enabled = controls.filter((x) => state.enabled.includes(x) !== (x === k));
      const set = enabled.length ? enabled : controls;
      prefs.setItem("layers", set.map((x) => x[0]).join(""));
      const stillVisible = (p) => inScope(p, state.scope) && p.ranges.some((r) => set.includes(r.kind));
      const chosen = ids[state.id];
      go({
        enabled: set,
        ...(chosen.shape && !stillVisible(chosen)
          ? { id: principles.find(stillVisible).id, tab: "bounds" }
          : {}),
      });
    }, k);
    b.prepend(el("i", "key"));
    hint(b, labels[k] + " · " + evidence[k]);
    b.setAttribute("aria-pressed", state.enabled.includes(k));
    layers.append(b);
  }
}

export function edgeButtons() {
  for (const kind of arrowKinds) {
    const b = button(kinds[kind], () => {
      const activeArrows = arrowKinds.filter((k) => state.activeArrows.includes(k) !== (kind === k));
      if (state.view === "map") prefs.setItem("arrows", activeArrows.map((k) => k[0]).join("") || "-");
      go({ activeArrows });
    }, "edgeKey " + kind);
    b.prepend(el("b", "", "↳"));
    b.setAttribute("aria-pressed", state.activeArrows.includes(kind));
    $("#arrows").append(b);
  }
}
