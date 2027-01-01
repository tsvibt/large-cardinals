// The news column.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, button, controls, div, el, go, hint, ids, link, prefs, reference, sources, stacked, state,
} from "./core.js";
import { note } from "./dialogs.js";
import { findings } from "../data/news.js";
import { selectedInView, showSelected } from "./map.js";
import { references } from "../data/catalog.js";
import { installPanels } from "./panels.js";

// From this width the column is open until somebody closes it.
const roomy = 2200;
const panel = $("#news"), toggleNews = $("#toggleNews"), main = $("main");
const closeNews = button("×", () => choose(false), "closeNews");
closeNews.setAttribute("aria-label", "Close news");

// On a narrow screen the news covers the page, and the rest cannot be reached until it is closed.
const covers = () => !panel.hidden && stacked();
function cover() {
  const on = covers();
  main.classList.toggle("newsOver", on);
  for (const part of [...(document.body?.children ?? []), ...main.children]) {
    if (![main, panel, $("#dialog"), $("#tip")].includes(part)) part.inert = on;
  }
}
function showNews(open) {
  const inView = selectedInView();
  panel.hidden = !open;
  $("#newsSplitter").hidden = !open;
  toggleNews.setAttribute("aria-expanded", String(open));
  main.classList.toggle("withNews", open);
  installPanels(main, prefs, open ? "panelWidthsWithNews" : "panelWidths", [400, 300, 240]);
  cover();
  if (inView && !stacked()) showSelected(); // the map has become narrower or wider
}

// The column follows the choice made before, or else the width. A page that the news would cover starts without it.
function wanted() {
  if (stacked()) return false;
  const chosen = prefs.getItem("news");
  return chosen ? chosen === "open" : document.body?.clientWidth >= roomy;
}
let last;
export function fitNews() {
  const open = wanted();
  if (open !== last) showNews(open);
  else cover();
  last = open;
}
// Opened or closed by hand. Only the choice about the column is remembered.
function choose(open) {
  if (!stacked()) prefs.setItem("news", open ? "open" : "closed");
  showNews(open);
  last = wanted();
  if (covers()) {
    globalThis.scrollTo?.(0, 0);
    closeNews.focus();
  } else if (!open) toggleNews.focus({ preventScroll: true });
}
// Another entry was chosen: show it.
export function uncover() {
  if (covers()) choose(false);
}

const filters = ["All", "Candidate", "Paper", "Lean", "Literature"];
let selected = "All";
const buttons = filters.map((kind) =>
  button(kind, () => {
    selected = kind;
    panel.scrollTop = 0;
    drawNews();
  })
);

const dateLabel = new Intl.DateTimeFormat("en-US", {
  timeZone: "America/Los_Angeles",
  month: "short",
  day: "numeric",
  year: "numeric",
});
const shortDate = new Intl.DateTimeFormat("en-US", { timeZone: "America/Los_Angeles", month: "short", day: "numeric" });
function drawNews() {
  const list = $("#newsList");
  list.replaceChildren();
  buttons.forEach((b, i) => b.setAttribute("aria-pressed", String(filters[i] === selected)));
  const all = selected === "All";
  let lastDay = "";
  for (const [day, kind, title, summary, source, targets] of findings) {
    if (!all && selected !== kind) continue;
    if (day !== lastDay) list.append(el("h3", "newsDay", dateLabel.format(new Date(day + "T12:00:00Z"))));
    lastDay = day;
    const item = el("article", "finding " + kind.toLowerCase());
    const read = sources[source]
      ? button("Read note", () => note(source))
      : Object.hasOwn(references, source)
      ? (reference(source) ? link(...reference(source)) : el("span"))
      : el("span");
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
          uncover();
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
// Called once, after the first drawing.
export function startNews() {
  const newest = new Date(findings.map(([day]) => day).sort().at(-1) + "T12:00:00Z");
  toggleNews.append(el("span", "newsDate", shortDate.format(newest)));
  toggleNews.setAttribute("aria-label", "News, newest item " + dateLabel.format(newest));
  toggleNews.onclick = () => choose(panel.hidden);
  panel.onkeydown = (event) => {
    if (event.key === "Escape" && covers()) choose(false);
  };
  $(".newsTop").append(closeNews);
  $("#newsFilters").append(...buttons);
  drawNews();
  // The page zoom changes the width too, without a resize of the window.
  if (document.body) new ResizeObserver(fitNews).observe(document.body);
}
