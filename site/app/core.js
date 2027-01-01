// Shared by every view: helpers for building elements, the address and the state read from it, saved settings,
// and the pieces that several views show.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { conclusions } from "./inference.js";
import { kinds } from "./relations.js";
import { reviewIds, statusLabels, statusMarks } from "../data/literature.js";
import { drawnFrom, formOf, groups, inScope, onScale, secondary } from "./layout.js";
import { principles, references, rows } from "../data/catalog.js";
import { features, glyph, icon } from "./art.js";

export const $ = (s) => document.querySelector(s);
export const el = (tag, cls = "", txt = "") => {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  if (txt) node.textContent = txt;
  return node;
};
export const div = (cls, txt) => el("div", cls, txt);
export function button(name, fn, cls = "") {
  const b = el("button", cls, name);
  b.onclick = fn;
  return b;
}
export function link(label, url) {
  const a = el("a", "pill", label + " ↗");
  a.href = url;
  a.target = "_blank";
  a.rel = "noopener noreferrer";
  return a;
}
// A link to the page of a source note, or its name alone where the note has no page. The ways back lead to the same entry.
export function noteLink(key, label, cls = "pill") {
  const { page } = sources[key];
  if (!page) return el("span", "pending", label + " (not yet published)");
  const a = el("a", cls, label);
  a.href = page;
  return a;
}
export const ids = Object.fromEntries([...rows, ...principles].map((x) => [x.id, x]));
// The id that an address names. Small and capital letters count as the same, except for s, ds and sh: each is the id of
// a landmark, and in capitals the code of a principle. Some programs write the plus sign of LP+ as %2B.
const anyCase = new Map(Object.keys(ids).map((id) => [id.toLowerCase(), id]));
const named = (text = "") => {
  const id = text.replace(/%2b/i, "+");
  return Object.hasOwn(ids, id) ? id : anyCase.get(id.toLowerCase());
};
export const title = (id) => ids[id]?.name || id;
export const labels = { paper: "Paper", lean: "Lean", goal: "Open" };
export const controls = Object.keys(labels);
// newsSlugs: the address of each item of the news. newsTexts: its text, if that has formulas, by the address. terms: the words that the statement of a principle defines.
// records: for each principle the name, the row of buttons and the file of its record. lean: the state of the Lean builds.
// leanFiles: the address of the Lean packages on GitHub, or null while the repository is not public.
export let sources, pages, newsSlugs, newsTexts, terms, records, lean, leanFiles;
export let forms = [];
export function useSite(site) {
  ({ sources, pages, news: newsSlugs, newsTexts, terms, records, lean, leanFiles } = site);
  // A record has the name without the code of another principle in front.
  for (const [id, record] of Object.entries(records)) if (record.name) ids[id].name = record.name;
  // What the glyph of a principle shows.
  for (const p of principles) p.features = features(p, records[p.id], drawnFrom(p.id), onScale(p));
  // The classes that occur, Π before Σ and the simplest first, and last "none" for a principle whose record gives no class.
  forms = [...new Set(principles.map(formOf))].sort((a, b) => (a === "none") - (b === "none") || a.at(-3) - b.at(-3) || (a < b ? -1 : 1));
}
// Every address is built from this file's own place, so the site works under any path.
export const data = (name) => new URL("../data/" + name, import.meta.url);
// The reading pages are left out of a build until their text is in the repository.
export function reference(key) {
  const [label, url] = references[key];
  const page = url.match(/^review\/([a-z-]+)\.html/)?.[1];
  return page && !pages.includes(page) ? null : [label, url];
}
export const chart = $("#chart"),
  detail = $("#detail"),
  dialog = $("#dialog"),
  content = $("#content");
export const views = ["map", "list", "literature", "implications", "origins"];
export const tabs = ["bounds", "statement", "history"];
export const reportFilters = { all: "All", review: "Expanded review", ...statusLabels };
export const sourceScopes = { all: "All sources", project: "Project", literature: "Literature", review: "Expanded review" };
export const prefs = {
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
  removeItem(key) {
    try {
      localStorage.removeItem("cardinals:" + key);
    } catch { /* Nothing was kept. */ }
  },
};
// Kept by earlier versions, and no longer read.
for (const key of ["news", "intro", "key"]) prefs.removeItem(key);

// Escape closes what opened last, the news or the key. An open dialog comes first and closes by itself, and a search
// field is emptied first.
const openParts = [];
export function escapeCloses(close, open) {
  if (openParts.includes(close)) openParts.splice(openParts.indexOf(close), 1);
  if (open) openParts.push(close);
}
document.addEventListener("keydown", (e) => {
  if (e.key !== "Escape" || e.defaultPrevented || e.isComposing || dialog.open) return;
  if (e.target?.type === "search" && e.target.value) return;
  openParts.at(-1)?.();
});

export let state = {};
export const arrowKinds = Object.keys(kinds);

// The item that an address such as #news/<slug> names, "" for #news, and null for every other address. Such an address
// says nothing about the view behind the news. On a first visit that is the map.
export const newsItem = () => location.hash.match(/^#news(?:\/|$)(.*)/)?.[1] ?? null;

function read() {
  const [view, code, tab, sort, filter, folds, arrows, scope, status, hiding] =
    (newsItem() === null ? location.hash.slice(1) : "").split("/");
  const enabled = controls.filter((k) => (filter || prefs.getItem("layers") || "plg").includes(k[0]));
  const raw = folds ?? prefs.getItem("families") ?? "-";
  const id = named(code), item = ids[id] ?? null;
  const library = view === "literature" || (view === "map" && item?.ranges?.length === 0);
  const selected = library ? (item?.status ? item : ids.LT) : item;
  const subset =
    Object.hasOwn(sourceScopes, scope) && !(view === "list" && ["literature", "review"].includes(scope)) &&
      (!selected?.shape || inScope(selected, scope))
      ? scope
      : "all";
  const open = groups.filter((g) =>
    raw === "all" || raw.split(",").includes(g) || (item?.id && secondary(item) && item.family === g)
  );
  // The address and the saved setting name the classes that are hidden, so a class that is new in the data is shown. An
  // entry that an address, a link or the search asks for is never hidden by its class.
  const hidden = (hiding ?? prefs.getItem("hiddenClasses") ?? "-").split(",");
  const asked = selected?.shape && ["map", "list"].includes(library ? "literature" : view || "map") && formOf(selected);
  const shownForms = forms.filter((form) => form === asked || !hidden.includes(formKey(form)));
  const activeArrows = arrowKinds.filter((k) =>
    (arrows ?? prefs.getItem("arrows") ?? "dra").includes(k[0])
  );
  return {
    open,
    activeArrows,
    classes: shownForms.length ? shownForms : forms,
    scope: subset,
    status: Object.hasOwn(reportFilters, status) && matchesStatus(selected, status) ? status : "all",
    view: library ? "literature" : views.includes(view) ? view : "map",
    id: view === "implications" && !conclusions.has(id) ? "e" : selected?.id || "F",
    tab: view === "implications"
      ? (["to", "catalogue"].includes(tab) ? tab : "from")
      : tabs.includes(tab)
      ? tab
      : "",
    reverse: (sort || prefs.getItem("order")) === "up",
    enabled: ["literature", "review"].includes(subset) && !enabled.includes("paper")
      ? controls
      : enabled.length
      ? enabled
      : controls,
  };
}
// A class in an address: p02 for Pi^0_2, s11 for Sigma^1_1.
export const formKey = (form) => form === "none" ? form : form[0].toLowerCase() + form.replace(/\D/g, "");
export const hiddenForms = (classes) => forms.filter((form) => !classes.includes(form)).map(formKey).join(",") || "-";
// Older addresses name a part of the panel in the third place. New ones do so only under Implications.
export function hash(s) {
  return "#" +
    [
      s.view,
      s.id,
      s.view === "implications" ? s.tab : "-",
      s.reverse ? "up" : "down",
      s.enabled.map((k) => k[0]).join(""),
      s.open.length === groups.length ? "all" : s.open.join(",") || "-",
      s.activeArrows.map((k) => k[0]).join("") || "-",
      s.scope,
      s.status,
      hiddenForms(s.classes),
    ].join("/");
}
// Take the state from the address. Returns the one before.
export function follow() {
  const old = state;
  state = read();
  return old;
}
export const stacked = () => document.body?.clientWidth <= 1030;
export function go(patch, focus = false) {
  const next = { ...state, ...patch };
  location.hash = hash(next);
  if (stacked()) setTimeout(() => reveal(focus, "view" in patch), 25);
}
// Below 1031 px the panel is under the chart. The strip over the chart names the new entry, so the page stays where
// it is while the strip is on screen. Further down the page, a link to a view leads up to the chart, and any other
// link to an entry leads to the top of the panel.
function reveal(focus, toView) {
  const box = $("#strip").getBoundingClientRect();
  const above = box.top < 0, below = box.bottom > globalThis.innerHeight;
  if (!above && !below) return;
  if (toView ? above || focus : focus) (toView || !above ? $("#workspace") : detail).scrollIntoView({ block: "start" });
}
export const select = (id) => {
  if (state.view === "literature" && !ids[id].status) {
    go({ view: "map", id, tab: "bounds", enabled: controls }, true);
    return;
  }
  const hidden = ids[id].ranges?.every((r) => !state.enabled.includes(r.kind));
  go({ id, tab: "bounds", ...(hidden ? { enabled: controls } : {}) }, true);
};

export function explore(id, tab) {
  go({ view: "implications", id, tab, activeArrows: arrowKinds });
}
export function openReports(review) {
  const id = review
    ? (reviewIds.has(state.id) ? state.id : "GT")
    : (ids[state.id].status ? state.id : "LT");
  go({ view: "literature", id, tab: "bounds", status: review ? "review" : "all" });
}

// The family that was just folded, and where its button was on the screen. The next drawing keeps it there.
let anchor;
export function takeAnchor() {
  const taken = anchor;
  anchor = null;
  return taken;
}
export function toggleFamily(group) {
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

export const order = () => state.reverse ? [...rows].reverse() : rows;
export const describe = (p) => p.id + " · " + p.name;
export function hint(node, txt) {
  node.dataset.hint = txt;
  node.setAttribute("aria-label", txt.replaceAll("\n", ". "));
  return node;
}

export function sourceName(p) {
  return p.status ? "From the literature" : "Our project";
}
export function literatureTag() {
  const tag = el("span", "literatureTag", "LIT");
  tag.prepend(icon("literature"));
  tag.setAttribute("aria-label", "From the literature");
  return tag;
}

// A link to a principle. Literature shows no principle of the project, so there it leads to the map, as select() does.
export function memberLink(p, cls) {
  const a = el("a", cls), away = state.view === "literature" && !p.status;
  a.href = hash({ ...state, id: p.id, ...(away ? { view: "map", enabled: controls } : {}) });
  if (state.id === p.id) a.setAttribute("aria-current", "true");
  a.onclick = (event) => {
    if (event && (event.metaKey || event.ctrlKey || event.shiftKey || event.altKey)) return;
    event?.preventDefault();
    if (dialog.open) dialog.close();
    select(p.id);
  };
  return a;
}

export function node(id) {
  const item = ids[id];
  if (!item) return el("span", "muted", id);
  const b = button(item.name, () => select(id), "small" + (state.id === id ? " active" : ""));
  if (item.shape) b.prepend(glyph(item.features, 28));
  if (item.status) b.prepend(literatureTag());
  return b;
}

export function badge(status) {
  return el("span", "badge lit-" + status, statusMarks[status] + " " + statusLabels[status]);
}
export function matchesStatus(p, status) {
  if (status === "review") return reviewIds.has(p?.id);
  return status === "all" || p?.status === status || p?.extra?.status === status;
}
