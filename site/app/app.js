// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
import { conclusions, wording } from "./inference.js";
import { findings, reviewedThrough } from "../data/news.js";
import { comparisons, moreSources, notes } from "../data/details.js";
import { guide as guideText, guideSources } from "../data/guide.js";
import { kinds, rail, relations } from "./relations.js";
import { literature, projectVariants, reviewGroups, reviewIds, statusLabels, statusMarks } from "../data/literature.js";
import { arrange, consequence, families, groups, inScope, secondary } from "./layout.js";
import { origins, principles, references, rows } from "../data/catalog.js";
import { glyph, icon } from "./art.js";
import { installPanels, pageScale } from "./panels.js";

const $ = (s) => document.querySelector(s);
const el = (tag, cls = "", txt = "") => {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  if (txt) node.textContent = txt;
  return node;
};
const div = (cls, txt) => el("div", cls, txt);
function button(name, fn, cls = "") {
  const b = el("button", cls, name);
  b.onclick = fn;
  return b;
}
function link(label, url) {
  const a = el("a", "pill", label + " ↗");
  a.href = url;
  a.target = "_blank";
  a.rel = "noopener noreferrer";
  return a;
}
const ids = Object.fromEntries([...rows, ...principles].map((x) => [x.id, x]));
const title = (id) => ids[id]?.name || id;
const labels = { paper: "Paper", lean: "Lean", goal: "Open" };
const controls = Object.keys(labels);
let sources, pages;
// Every address is built from this file's own place, so the site works under any path.
const data = (name) => new URL("../data/" + name, import.meta.url);
// The reading pages are left out of a build until their text is in the repository.
function reference(key) {
  const [label, url] = references[key];
  const page = url.match(/^review\/([a-z-]+)\.html/)?.[1];
  return page && !pages.includes(page) ? null : [label, url];
}
const chart = $("#chart"),
  detail = $("#detail"),
  dialog = $("#dialog"),
  content = $("#content"),
  tip = $("#tip");
const views = ["map", "literature", "implications", "origins"];
const tabs = ["bounds", "statement", "history"];
const reportFilters = { all: "All", review: "Expanded review", ...statusLabels };
const sourceScopes = { all: "All sources", project: "Project", literature: "Literature", review: "Expanded review" };
const reviewTopics = new Map(reviewGroups.flatMap(([topic, list]) => list.map((id) => [id, topic])));
const reportsFor = (status) => status === "review"
  ? [...reviewIds].map((id) => ids[id])
  : literature.filter((p) => matchesStatus(p, status));
const prefs = {
  getItem(key) {
    try {
      return localStorage.getItem("cardinals:" + key);
    } catch {
      return null;
    }
  },
  setItem(key, value) {
    try {
      localStorage.setItem("cardinals:" + key, value);
    } catch { /* URL state remains available. */ }
  },
};
let state = {};
const arrowKinds = Object.keys(kinds);

function read() {
  const [view, id, tab, sort, filter, folds, arrows, scope, status] = location.hash.slice(1).split("/");
  const enabled = controls.filter((k) => (filter || prefs.getItem("layers") || "plg").includes(k[0]));
  const raw = folds ?? prefs.getItem("families") ?? "-";
  const item = Object.hasOwn(ids, id) ? ids[id] : null;
  const library = view === "literature" || (view === "map" && item?.ranges?.length === 0);
  const selected = library ? (item?.status ? item : ids.LT) : item;
  const subset =
    Object.hasOwn(sourceScopes, scope) && (!selected?.shape || inScope(selected, scope))
      ? scope
      : "all";
  const open = groups.filter((g) =>
    raw === "all" || raw.split(",").includes(g) || (item?.id && secondary(item) && item.family === g)
  );
  const activeArrows = arrowKinds.filter((k) =>
    (arrows ?? prefs.getItem("arrows") ?? "dra").includes(k[0])
  );
  return {
    open,
    activeArrows,
    scope: subset,
    status: Object.hasOwn(reportFilters, status) && matchesStatus(selected, status) ? status : "all",
    view: library ? "literature" : views.includes(view) ? view : "map",
    id: view === "implications" && !conclusions.has(id) ? "e" : selected?.id || "F",
    tab: view === "implications"
      ? (["to", "catalogue"].includes(tab) ? tab : "from")
      : tabs.includes(tab)
      ? tab
      : "bounds",
    reverse: (sort || prefs.getItem("order")) === "up",
    enabled: ["literature", "review"].includes(subset) && !enabled.includes("paper")
      ? controls
      : enabled.length
      ? enabled
      : controls,
  };
}
function hash(s) {
  return "#" +
    [
      s.view,
      s.id,
      s.tab,
      s.reverse ? "up" : "down",
      s.enabled.map((k) => k[0]).join(""),
      s.open.length === groups.length ? "all" : s.open.join(",") || "-",
      s.activeArrows.map((k) => k[0]).join("") || "-",
      s.scope,
      s.status,
    ].join("/");
}
const stacked = () => document.body?.clientWidth <= 1030;
function go(patch, focus = false) {
  const next = { ...state, ...patch };
  location.hash = hash(next);
  if (focus && stacked()) {
    setTimeout(() => detail.scrollIntoView({ block: "start" }), 25);
  }
}
const select = (id) => {
  if (state.view === "literature" && !ids[id].status) {
    go({ view: "map", id, tab: "bounds", enabled: controls }, true);
    return;
  }
  const hidden = ids[id].ranges?.every((r) => !state.enabled.includes(r.kind));
  go({ id, tab: "bounds", ...(hidden ? { enabled: controls } : {}) }, true);
};

const order = () => state.reverse ? [...rows].reverse() : rows;
const describe = (p) => p.id + " · " + p.name;
function hint(node, txt) {
  node.dataset.hint = txt;
  node.setAttribute("aria-label", txt.replaceAll("\n", ". "));
  return node;
}
document.addEventListener("pointermove", (event) => {
  const target = event.target.closest("[data-hint]");
  if (!target || event.pointerType === "touch" || dialog.open) {
    tip.hidden = true;
    return;
  }
  tip.textContent = target.dataset.hint;
  tip.classList.toggle("groupTip", target.hasAttribute("aria-haspopup"));
  tip.hidden = false;
  const scale = pageScale(), x = event.clientX / scale, y = event.clientY / scale;
  tip.style.left = Math.max(4, Math.min(innerWidth / scale - tip.offsetWidth - 10, x + 15)) + "px";
  tip.style.top = Math.max(4, y + tip.offsetHeight + 20 > innerHeight / scale
    ? y - tip.offsetHeight - 12
    : y + 15) + "px";
});
for (const type of ["scroll", "pointerdown", "pointerleave"]) {
  document.addEventListener(type, () => tip.hidden = true, true);
}

function modal(name, cls = "") {
  dialog.className = cls;
  $(".modalhead h2").textContent = name;
  content.replaceChildren();
  if (!dialog.open) dialog.showModal();
  content.scrollTop = 0;
}
$("#close").onclick = () => dialog.close();
dialog.onclick = (e) => {
  const b = dialog.getBoundingClientRect();
  if (
    e.target === dialog &&
    (e.clientX < b.left || e.clientX > b.right || e.clientY < b.top || e.clientY > b.bottom)
  ) dialog.close();
};
async function note(key) {
  const src = sources[key];
  modal(src.title, "source");
  if (src.later) content.append(el("h3", "", "Later results"), refs(src.later));
  content.append(
    src.url ? link("Open in the public repository", src.url) : el("span", "pending", "source text not yet published"),
    div("path", "Private working repository · cardinals/" + src.branch + " · " + src.commit.slice(0, 9) + " · " + src.path),
  );
  if (src.copy) {
    content.append(div("path", "The entry was written from that version. The text below was copied from another one: cardinals/" + src.copy.branch +
      " · " + src.copy.commit.slice(0, 9) + " · " + src.copy.path));
  }
  if (!src.text) return;
  const pre = el("pre", "", "Loading…");
  content.append(pre);
  try {
    const response = await fetch(data("sources/" + key + ".json"));
    if (!response.ok) throw Error("Source unavailable");
    pre.textContent = (await response.json()).text;
  } catch (err) {
    pre.textContent = err.message;
  }
}
function refs(keys) {
  const box = div("sources");
  for (const k of keys) {
    if (!references[k]) box.append(hint(button(sources[k].label + " ↗", () => note(k), "pill"), sources[k].title));
    else if (reference(k)) box.append(link(...reference(k)));
  }
  return box;
}
function guide() {
  modal("How to read the atlas");
  for (const [h, text] of guideText) {
    const p = text.replace("{notes}", Object.values(sources).filter((s) => s.note).length);
    content.append(el("h3", "", h), el("p", "", p));
    if (h.startsWith("Shapes")) {
      const strip = div("related");
      for (const shape of ["circle", "oct", "wave", "lump"]) strip.append(glyph(shape));
      content.append(strip);
    }
  }
  content.append(refs(guideSources));
}
function find() {
  modal("Find a principle or cardinal");
  const input = el("input"), list = div();
  input.placeholder = "Name, abbreviation or keyword";
  input.setAttribute("aria-label", "Search the atlas");
  content.append(input, list);
  function results() {
    list.replaceChildren();
    const normalize = (x) => x.normalize("NFD").replace(/\p{M}/gu, "").toLowerCase().replaceAll("-", " ");
    const q = normalize(input.value.trim());
    for (const item of [...principles, ...rows]) {
      if (
        !normalize(
          [
            item.name,
            item.id,
            item.summary,
            item.hint,
            item.statement,
            item.definition,
            item.reflection,
            item.by,
            item.topic,
            statusLabels[item.status],
            statusLabels[item.extra?.status],
            item.extra?.text,
            item.ranges?.map((r) => [r.label, r.audit, r.upper, r.lower].join(" ")).join(" "),
          ]
            .join(" "),
        ).includes(q)
      ) continue;
      const b = button("", () => {
        dialog.close();
        go({
          view: item.status && (state.view === "literature" || !item.ranges.length)
            ? "literature"
            : "map",
          id: item.id,
          tab: "bounds",
          enabled: controls,
        }, true);
      }, "jump");
      b.append(
        el("span", "", item.shape ? describe(item) : item.name),
        el(
          "small",
          "",
          item.status ? statusLabels[item.status] : item.shape ? sourceName(item) : "Landmark",
        ),
      );
      if (item.status) b.prepend(literatureTag());
      list.append(b);
    }
    if (!list.children.length) list.textContent = "No matching entry.";
  }
  input.oninput = results;
  input.onkeydown = (e) => {
    if (e.key === "Enter") list.firstElementChild?.click();
  };
  results();
  input.focus();
}
for (const name of [...views, "find", "help"]) $("#" + name).prepend(icon(name));
$("#find").onclick = find;
$("#help").onclick = guide;
document.addEventListener("keydown", (e) => {
  if (e.key === "/" && e.target?.tagName !== "INPUT" && !dialog.open && !e.metaKey && !e.ctrlKey) {
    e.preventDefault();
    find();
  }
});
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
function openReports(review) {
  const id = review
    ? (reviewIds.has(state.id) ? state.id : "GT")
    : (ids[state.id].status ? state.id : "LT");
  go({ view: "literature", id, tab: "bounds", status: review ? "review" : "all" });
}
$("#flip").onclick = () => {
  prefs.setItem("order", state.reverse ? "down" : "up");
  go({ reverse: !state.reverse });
};
let anchor;
function toggleFamily(group) {
  const open = group
    ? groups.filter((x) => state.open.includes(x) !== (group === x))
    : state.open.length === groups.length
    ? []
    : groups;
  prefs.setItem("families", open.join(","));
  if (group) {
    const button = chart.querySelector('[data-group="' + group + '"]');
    if (button) anchor = { group, y: button.getBoundingClientRect().top };
  }
  const current = ids[state.id];
  const hidden = !current.shape && secondary(current) && !open.includes(current.family);
  go({ open, ...(hidden ? { id: current.family } : {}) });
}
function sourceName(p) {
  return p.status ? "From the literature" : "Our project";
}
function literatureTag() {
  const tag = el("span", "literatureTag", "LIT");
  tag.prepend(icon("literature"));
  tag.setAttribute("aria-label", "From the literature");
  return tag;
}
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
function toolbar() {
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
      setTimeout(() => {
        const item = detail.querySelector(".claim." + r.kind);
        if (item && stacked()) item.scrollIntoView({ block: "nearest" });
        else if (item) {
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
const scopeText = {
  same: "The very same κ satisfies the target property.",
  exists: "The source assertion implies the target in V. Witnesses can change.",
  rank:
    "Vκ sees target cardinals above each bound below κ. This calculation makes no claim that they retain the property in V.",
  limit:
    "For each α < κ some target cardinal lies strictly between α and κ. The witnesses work in V as well as Vκ, and this set of witnesses is bounded in V.",
  ambient: "Above every ordinal in V there is a target cardinal in V.",
};
function edgeInfo(e) {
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
function explore(id, tab) {
  go({ view: "implications", id, tab, activeArrows: arrowKinds });
}
function explorer() {
  const incoming = state.tab === "to", catalogue = state.tab === "catalogue";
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
  if (catalogue) {
    drawLinks();
    $("#legend").append(
      el(
        "span",
        "",
        "Original comparisons, including drafts and interpretations. Use From or To for computed chains.",
      ),
    );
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
  const normalize = (x) => x.normalize("NFD").replace(/\p{M}/gu, "").toLowerCase();
  function list() {
    chart.replaceChildren();
    chart.scrollTop = 0;
    const q = normalize(search.value.trim());
    const hits = filtered.filter((e) => normalize(title(e[match]) + " " + e[match]).includes(q));
    for (const [mode, label] of inspectable) {
      const edges = hits.filter((e) => e.mode === mode);
      if (!edges.length) continue;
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
  list();
}
function edgeButtons() {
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
function memberLink(p, cls, tab) {
  const a = el("a", cls);
  a.href = hash({ ...state, id: p.id, tab });
  if (state.id === p.id) a.setAttribute("aria-current", "true");
  a.onclick = (event) => {
    if (event && (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey)) return;
    event?.preventDefault();
    if (dialog.open) dialog.close();
    go({ id: p.id, tab }, true);
  };
  return a;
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
function memberNav(members) {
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
function map() {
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
  for (
    const [s, t] of [
      ["✓", "Reviewed"],
      ["○", "Conditional lower"],
      ["◎", "Equivalent"],
      ["━", "Upper only"],
      ["Con", "Consistency"],
      ...(state.scope !== "project" && state.enabled.includes("paper")
        ? [["⊬", "Unprovable in lower theory"]]
        : []),
      ["R₁", "Σ₁ soundness"],
      ["R₂", "Π₂ reflection"],
      ["↝", "Off scale"],
    ]
  ) {
    const entry = el("span", "", t);
    entry.prepend(el("b", "", s));
    $("#legend").append(entry);
  }
  return selectedGroup;
}
function node(id) {
  const item = ids[id];
  if (!item) return el("span", "muted", id);
  const b = button(item.name, () => select(id), "small" + (state.id === id ? " active" : ""));
  if (item.shape) b.prepend(glyph(item.shape, 28));
  if (item.status) b.prepend(literatureTag());
  return b;
}
function drawLinks() {
  const rel = state.view === "implications";
  const data = rel ? order().flatMap((r) => r.links.map(([to, label]) => [r.id, to, label])) : origins;
  for (const [from, to, label, explanation, key] of data) {
    const line = div((rel ? "rel" : "tree") + ([from, to].includes(state.id) ? " active" : ""));
    const edge = rel && relations.find((e) =>
      e.from === from && e.to === to &&
      (label === "proper class in V"
        ? e.mode === "ambient"
        : label.includes("in Vκ") || label === "unbounded below κ"
        ? e.kind === "rank"
        : e.kind === "direct" && !label.includes("draft"))
    );
    line.append(
      node(from),
      edge ? button(label, () => edgeInfo(edge), "arrow " + edge.kind) : div("arrow", label),
      node(to),
    );
    if (!rel) {
      const ref = !references[key]
        ? button(explanation + " ↗", () => note(key))
        : reference(key)
        ? link(explanation, reference(key)[1])
        : el("span", "", explanation);
      ref.className = "note";
      line.append(ref);
    }
    chart.append(line);
  }
}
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
function inspect(selectedGroup) {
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
  hero.append(button("↑ Back to chart", () => $("#workspace").scrollIntoView(), "small return"));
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
function render() {
  const old = state;
  state = read();
  const x = chart.scrollLeft, y = chart.scrollTop;
  $("main").classList.toggle("mapping", state.view === "map");
  toolbar();
  chart.replaceChildren();
  $("#legend").replaceChildren();
  $("#arrows").replaceChildren();

  let selectedGroup;
  if (state.view === "map") selectedGroup = map();
  else if (state.view === "literature") libraryView();
  else if (state.view === "implications") explorer();
  else drawLinks();
  inspect(selectedGroup);
  document.title = title(state.id) + " · Large cardinal atlas";
  if (state.view === "implications" && state.tab !== "catalogue") {
    chart.scrollTop = 0;
    return;
  }
  if (state.view === "literature" && (old.view !== state.view || old.status !== state.status)) {
    chart.scrollTop = 0;
  } else if (old.view === state.view) {
    chart.scrollLeft = x;
    chart.scrollTop = old.reverse === state.reverse ? y : 0;
  }
  if (anchor) {
    const button = chart.querySelector('[data-group="' + anchor.group + '"]');
    if (button) {
      chart.scrollTop += (button.getBoundingClientRect().top - anchor.y) / pageScale();
      button.focus({ preventScroll: true });
    }
    anchor = null;
  } else if (
    old.view !== state.view || old.id !== state.id || old.reverse !== state.reverse ||
    old.open?.join() !== state.open.join() || old.scope !== state.scope || old.status !== state.status
  ) {
    const current = chart.querySelector(
      ".head.active,.row.active,.tree.active,.rel.active,.report.active",
    );
    if (!current) return;
    const box = chart.getBoundingClientRect(), rect = current.getBoundingClientRect();
    const axis = chart.querySelector(".axis");
    if (rect.right > box.right) chart.scrollLeft += (rect.right - box.right) / pageScale() + 12;
    else if (
      axis && current.classList.contains("head") && rect.left < axis.getBoundingClientRect().right
    ) chart.scrollLeft += (rect.left - axis.getBoundingClientRect().right) / pageScale() - 12;
    if (
      (old.reverse === state.reverse || !old.view) && (rect.top < box.top || rect.bottom > box.bottom)
    ) chart.scrollTop += (rect.top - box.top - box.height / 3) / pageScale();
  }
}
const panel = $("#news"), toggleNews = $("#toggleNews");
function showNews(open) {
  panel.hidden = !open;
  $("#newsSplitter").hidden = !open;
  toggleNews.setAttribute("aria-expanded", String(open));
  $("main").classList.toggle("withNews", open);
  installPanels($("main"), prefs, open ? "panelWidthsWithNews" : "panelWidths", [400, 300, 240]);
}
showNews(
  (prefs.getItem("news") || (stacked() ? "closed" : "open")) === "open",
);
try {
  ({ sources, pages } = await (await fetch(data("site.json"))).json());
  render();
  globalThis.addEventListener("hashchange", render);
} catch (err) {
  chart.textContent = "Could not load the atlas. " + err.message;
  throw err;
}

toggleNews.onclick = () => {
  showNews(panel.hidden);
  prefs.setItem("news", panel.hidden ? "closed" : "open");
  if (!panel.hidden && stacked()) panel.scrollIntoView();
};

const filters = ["All", "Candidate", "Paper", "Lean", "Commits", "Literature"];
let selected = "All", activity, limit = 20;
const buttons = filters.map((kind) =>
  button(kind, () => {
    selected = kind;
    limit = 20;
    panel.scrollTop = 0;
    drawNews();
  })
);
$("#newsFilters").append(...buttons);
const dateLabel = new Intl.DateTimeFormat("en-US", {
  timeZone: "America/Los_Angeles",
  month: "short",
  day: "numeric",
  year: "numeric",
});
function drawNews() {
  const list = $("#newsList");
  list.replaceChildren();
  buttons.forEach((b, i) => b.setAttribute("aria-pressed", String(filters[i] === selected)));
  const all = selected === "All", commits = selected === "Commits";
  if (all || commits) {
    if (activity === null) {
      list.append(
        div("newsStatus", "Repository updates unavailable. Showing saved findings where available."),
      );
    }
    if (activity === undefined) list.append(div("newsStatus", "Loading repository updates…"));
    const updates = (activity || []).filter((c) => commits || c.time > reviewedThrough);
    if (updates.length) {
      list.append(div("newsStatus", "Repository updates · Unreviewed commit messages"));
      for (const c of updates.slice(0, commits ? limit : 2)) {
        const item = el("article", "update");
        const a = link(c.title, "https://github.com/tsvibt/large-cardinals/commit/" + c.sha);
        a.className = "commitLink";
        item.append(
          div("newsMeta", dateLabel.format(c.time * 1000) + " · " + c.sha.slice(0, 7)),
          a,
        );
        list.append(item);
      }
      if (commits && updates.length > limit) {
        list.append(button("Show more", () => {
          limit += 20;
          drawNews();
        }, "moreNews"));
      }
      if (all && updates.length > 2) {
        list.append(button("All repository updates →", buttons[4].onclick, "moreNews"));
      }
    } else if (commits && activity) list.append(div("newsStatus", "No repository updates yet."));
  }
  let last = "";
  for (const [day, kind, title, summary, source, targets] of findings) {
    if (!all && selected !== kind) continue;
    if (day !== last) list.append(el("h3", "newsDay", dateLabel.format(new Date(day + "T12:00:00Z"))));
    last = day;
    const item = el("article", "finding " + kind.toLowerCase());
    const read = sources[source]
      ? button("Read note", () => note(source))
      : Object.hasOwn(references, source)
      ? (reference(source) ? link(...reference(source)) : el("span"))
      : el("span", "", "Commit " + source.slice(0, 7));
    read.className = "newsRead";
    const meta = div("newsMeta");
    meta.append(el("span", "", kind), read);
    item.append(meta, el("h4", "", title), el("p", "", summary));
    if (targets?.length) {
      const links = div("related");
      for (const id of targets) {
        const chosen = ids[id];
        const review = kind === "Literature";
        const report = review && chosen.status;
        const b = button(id + (report ? " report ›" : " on map ›"), () => {
          go({
            view: report ? "literature" : "map",
            id,
            tab: "bounds",
            scope: review ? "review" : state.scope,
            status: review ? "review" : "all",
            enabled: chosen.ranges.some((r) => state.enabled.includes(r.kind)) ? state.enabled : controls,
          }, true);
        }, "pill");
        links.append(hint(b, ids[id].name));
      }
      item.append(links);
    }
    list.append(item);
  }
}
async function refreshNews() {
  let next;
  try {
    const response = await fetch(data("activity.json"));
    next = (await response.json()).commits ?? null;
  } catch {
    next = null;
  }
  if (
    next?.[0]?.sha !== activity?.[0]?.sha || Boolean(next) !== Boolean(activity) || activity === undefined
  ) {
    activity = next;
    drawNews();
  }
}
drawNews();
await refreshNews();

function badge(status) {
  return el("span", "badge lit-" + status, statusMarks[status] + " " + statusLabels[status]);
}
function matchesStatus(p, status) {
  if (status === "review") return reviewIds.has(p?.id);
  return status === "all" || p?.status === status || p?.extra?.status === status;
}
function libraryView() {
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
