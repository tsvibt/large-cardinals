// The news column.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, button, controls, data, div, el, go, hint, ids, link, prefs, reference, sources, stacked, state,
} from "./core.js";
import { note } from "./dialogs.js";
import { findings, reviewedThrough } from "../data/news.js";
import { references } from "../data/catalog.js";
import { installPanels } from "./panels.js";

const panel = $("#news"), toggleNews = $("#toggleNews");
export function showNews(open) {
  panel.hidden = !open;
  $("#newsSplitter").hidden = !open;
  toggleNews.setAttribute("aria-expanded", String(open));
  $("main").classList.toggle("withNews", open);
  installPanels($("main"), prefs, open ? "panelWidthsWithNews" : "panelWidths", [400, 300, 240]);
}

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

// Called once, after the first drawing.
export async function startNews() {
  toggleNews.onclick = () => {
    showNews(panel.hidden);
    prefs.setItem("news", panel.hidden ? "closed" : "open");
    if (!panel.hidden && stacked()) panel.scrollIntoView();
  };
  $("#newsFilters").append(...buttons);
  drawNews();
  await refreshNews();
}
