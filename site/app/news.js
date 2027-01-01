// The news column.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, button, controls, div, el, escapeCloses, go, hash, hint, ids, link, newsItem, newsSlugs, newsTexts, noteLink, prefs, reference, sources,
  stacked, state,
} from "./core.js";
import { findings } from "../data/news.js";
import { selectedInView, showSelected } from "./map.js";
import { references } from "../data/catalog.js";
import { installPanels, pageScale } from "./panels.js";
import { build } from "./record.js";

const panel = $("#news"), toggleNews = $("#toggleNews"), main = $("main");
const closeNews = button("×", () => close(), "closeNews");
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
  escapeCloses(close, open);
  if (covers()) globalThis.scrollTo?.(0, 0);
  if (inView && !stacked()) showSelected(); // the map has become narrower or wider
}

// Closed at first at every width. A column that somebody opened stays open at the next visit. A page that the news
// would cover starts without it.
const wanted = () => !stacked() && prefs.getItem("newsTab") === "open";
let last;
export function fitNews() {
  const open = wanted();
  if (open !== last) showNews(open);
  else cover();
  last = open;
}
// Opened or closed by hand. Only the choice about the column is remembered.
function choose(open) {
  if (!stacked()) prefs.setItem("newsTab", open ? "open" : "closed");
  showNews(open);
  last = wanted();
  if (covers()) closeNews.focus();
  else if (!open) toggleNews.focus({ preventScroll: true });
}
function close() {
  // The address of an item would open the news again at a reload.
  if (newsItem() !== null) globalThis.history?.replaceState(null, "", hash(state));
  choose(false);
}
// Another entry was chosen: show it.
export function uncover() {
  if (covers()) choose(false);
}
// The address names an item: open the news there, whatever was remembered, and leave what is remembered alone.
// An unknown name opens the news at the top.
export function openItem() {
  if (selected !== "All") {
    selected = "All";
    drawNews();
  }
  if (panel.hidden) showNews(true);
  const item = items.get(newsItem());
  panel.scrollTop = 0;
  if (!item) return closeNews.focus();
  panel.scrollTop = (item.getBoundingClientRect().top - $(".newsTop").getBoundingClientRect().bottom) / pageScale();
  item.querySelector(".newsTitle").focus({ preventScroll: true });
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
const items = new Map(); // by the name in the address
function drawNews() {
  const list = $("#newsList");
  list.replaceChildren();
  items.clear();
  buttons.forEach((b, i) => b.setAttribute("aria-pressed", String(filters[i] === selected)));
  const all = selected === "All";
  let lastDay = "";
  for (const [i, [day, kind, title, summary, source, targets]] of findings.entries()) {
    if (!all && selected !== kind) continue;
    if (day !== lastDay) list.append(el("h3", "newsDay", dateLabel.format(new Date(day + "T12:00:00Z"))));
    lastDay = day;
    const item = el("article", "finding " + kind.toLowerCase());
    const read = sources[source]
      ? noteLink(source, "Read note")
      : Object.hasOwn(references, source)
      ? (reference(source) ? link(...reference(source)) : el("span"))
      : el("span");
    read.className = "newsRead";
    const meta = div("newsMeta");
    meta.append(el("span", "", kind), read);
    const heading = el("h4"), address = el("a", "newsTitle", title);
    address.href = "#news/" + newsSlugs[i];
    items.set(newsSlugs[i], item);
    heading.append(address);
    const typeset = newsTexts[newsSlugs[i]], text = el("p", "", typeset ? undefined : summary);
    if (typeset) text.append(...build(typeset));
    item.append(meta, heading, text);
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
  $("#newsDate").textContent = "newest item " + dateLabel.format(newest);
  toggleNews.setAttribute("aria-label", "News, newest item " + dateLabel.format(newest));
  toggleNews.onclick = () => panel.hidden ? choose(true) : close();
  $(".newsTop").append(closeNews);
  $("#newsFilters").append(...buttons);
  drawNews();
  if (newsItem() !== null) openItem();
  // The page zoom changes the width too, without a resize of the window.
  if (document.body) new ResizeObserver(fitNews).observe(document.body);
}
