// The implication lists, and the dialog with the steps of one implication.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { $, button, chart, content, dialog, div, el, explore, go, ids, node, order, state, title } from "./core.js";
import { modal, nameRank, plain, refs } from "./dialogs.js";
import { edgeButtons } from "./bar.js";
import { listIntro, selectedFirst } from "./origins.js";
import { conclusions, wording } from "./inference.js";
import { relations } from "./relations.js";
import { rows } from "../data/catalog.js";

const scopeText = {
  same: "The very same κ satisfies the target property.",
  exists: "The source assertion implies the target in V. Witnesses can change.",
  rank:
    "Vκ sees target cardinals above each bound below κ. This calculation makes no claim that they retain the property in V.",
  limit:
    "For each α < κ some target cardinal lies strictly between α and κ. The witnesses work in V as well as Vκ, and this set of witnesses is bounded in V.",
  ambient: "Above every ordinal in V there is a target cardinal in V.",
};
export function edgeInfo(e) {
  const src = ids[e.from], dst = ids[e.to];
  modal(src.name + " → " + dst.name);
  content.append(el("h3", "proofKind " + e.kind, wording[e.mode]), el("p", "", scopeText[e.mode]));
  for (const [i, step] of e.path.entries()) {
    const box = div("proofStep");
    const label = step.mode === "rename" ? "Name the class" : wording[step.mode];
    box.append(
      div("eyebrow", (i + 1) + " · " + label),
      el("h3", "", title(step.from) + " → " + title(step.to)),
      el("p", "", step.reason),
    );
    if (step.absolute) {
      box.append(
        el(
          "p",
          "",
          "The target test below κ uses only sets present in the inaccessible rank Vκ. Its witnesses therefore also work in V.",
        ),
      );
    }
    if (i && step.mode !== "rename") {
      const before = e.path[i - 1].result;
      const why = before === "rank"
        ? "Apply this step inside Vκ."
        : before === "ambient" && step.mode === "limit"
        ? "Choose a source witness above the bound, then a smaller target witness still above it."
        : before === "exists" && step.mode === "limit"
        ? "A single witness suffices here."
        : "";
      box.append(
        div("proofResult", (why ? why + " " : "") + "From " + src.name + " · " + wording[step.result]),
      );
    }
    if (step.refs.length) box.append(refs(step.refs));
    content.append(box);
  }
  const actions = div("related");
  actions.append(button("All consequences of " + src.name, () => {
    dialog.close();
    explore(src.id, "from");
  }, "small"));
  for (const item of [src, dst]) {
    actions.append(button(item.name + " on map", () => {
      dialog.close();
      go({ view: "map", id: item.id, tab: "bounds" }, true);
    }, "small"));
  }
  content.append(actions);
}

export function explorer() {
  const incoming = state.tab === "to";
  const layers = $("#layers");
  const choose = el("select", "landmark");
  choose.setAttribute("aria-label", "Landmark to compare");
  for (const row of [...rows].sort((a, b) => a.name.localeCompare(b.name))) {
    const option = el("option", "", row.name);
    option.value = row.id;
    choose.append(option);
  }
  choose.value = state.id;
  choose.onchange = () => explore(choose.value, incoming ? "to" : "from");
  for (const [tab, label] of [["from", "From"], ["to", "To"], ["catalogue", "Catalogue"]]) {
    const b = button(label, () => explore(state.id, tab), "exploreTab");
    b.setAttribute("aria-pressed", String(tab === state.tab));
    layers.append(b);
  }
  if (state.tab === "catalogue") {
    catalogue();
    return;
  }
  layers.append(choose);
  edgeButtons();
  const search = el("input", "proofSearch");
  search.type = "search";
  search.placeholder = incoming ? "Filter hypotheses…" : "Filter consequences…";
  search.setAttribute("aria-label", search.placeholder);
  layers.append(search);
  const orderIndex = new Map(order().map((r, i) => [r.id, i]));
  const match = incoming ? "from" : "to";
  const available = incoming ? relations.filter((e) => e.to === state.id) : conclusions.get(state.id);
  const filtered = available.filter((e) => state.activeArrows.includes(e.kind))
    .sort((a, b) => orderIndex.get(a[match]) - orderIndex.get(b[match]));
  const inspectable = [
    ["ambient", "Class-many in V"],
    ["same", "Same cardinal"],
    ["limit", "Unbounded below κ in V and Vκ"],
    ["rank", "Class-many inside Vκ"],
    ["exists", "Implications in V"],
  ];
  // The same order as in the search: the best name first, in its group, and the group that has it first.
  const rank = (e, q) => {
    if (!q) return 0;
    const best = nameRank(ids[e[match]], q);
    return best === Infinity && e[match].toLowerCase() === q ? 5 : best;
  };
  function list() {
    chart.replaceChildren();
    chart.scrollTop = 0;
    const q = plain(search.value);
    const ranks = new Map(filtered.map((e) => [e, rank(e, q)]));
    const hits = filtered.filter((e) => ranks.get(e) < Infinity).sort((a, b) => ranks.get(a) - ranks.get(b));
    const found = inspectable.map(([mode, label]) => [label, hits.filter((e) => e.mode === mode)])
      .filter(([, edges]) => edges.length)
      .sort(([, a], [, b]) => ranks.get(a[0]) - ranks.get(b[0]));
    for (const [label, edges] of found) {
      const group = div("proofGroup " + edges[0].kind);
      group.append(el("h3", "", label), el("span", "", String(edges.length)));
      chart.append(group);
      for (const e of edges) {
        const line = button("", () => edgeInfo(e), "proofLink " + e.kind);
        line.append(
          el("span", "", title(e[match])),
          el("small", "", e.path.length === 1 ? "1 step ›" : e.path.length + " steps ›"),
        );
        chart.append(line);
      }
    }
    if (filtered.length && !hits.length) {
      chart.append(div("block", "No matching names in these results."));
    }
    if (!filtered.length) {
      chart.append(div(
        "block",
        available.length
          ? "No results with these filters. Enable another arrow type."
          : "No chain recorded in this direction. Check the catalogue for other comparisons.",
      ));
    }
    $("#legend").replaceChildren(
      el(
        "span",
        "",
        hits.length +
          " results · Click for reasoning and sources. Missing paths leave the question open here.",
      ),
    );
  }
  search.oninput = list;
  search.onkeydown = (e) => {
    if (e.key !== "Enter" || e.isComposing || !search.value.trim()) return;
    e.preventDefault();
    chart.querySelector(".proofLink")?.click();
  };
  list();
}

function catalogue() {
  listIntro(
    "Catalogue",
    "Comparisons as first recorded, including drafts and interpretations; a grey arrow has no computed implication behind it.",
  );
  const lines = order().flatMap((r) => r.links.map(([to, label]) => [r.id, to, label]));
  selectedFirst(lines, ([from, to, label]) => {
    const line = div("rel" + ([from, to].includes(state.id) ? " active" : ""));
    const inRank = label.includes("in Vκ");
    const edge = relations.find((e) =>
      e.from === from && e.to === to &&
      (label === "proper class in V"
        ? e.mode === "ambient"
        : inRank || label === "unbounded below κ"
        ? e.kind === "rank"
        : e.kind === "direct" && !label.includes("draft"))
    );
    line.append(
      node(from),
      edge
        ? button(label, () => edgeInfo(edge), "arrow " + edge.kind)
        : div("arrow" + (inRank ? " rank" : ""), label),
      node(to),
    );
    return line;
  });
}
