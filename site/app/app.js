// Starts the atlas and draws it again at every change of the address.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { $, chart, data, follow, prefs, stacked, state, takeAnchor, title, useSite } from "./core.js";
import { toolbar } from "./bar.js";
import { map } from "./map.js";
import { explorer } from "./implications.js";
import { originList } from "./origins.js";
import { inspect } from "./selection.js";
import { libraryView } from "./library.js";
import { showNews, startNews } from "./news.js";
import { pageScale } from "./panels.js";

function render() {
  const old = follow();
  const x = chart.scrollLeft, y = chart.scrollTop;
  $("main").classList.toggle("mapping", state.view === "map");
  $("#intro").hidden = state.view !== "map";
  toolbar();
  chart.replaceChildren();
  $("#legend").replaceChildren();
  $("#arrows").replaceChildren();

  let selectedGroup;
  if (state.view === "map") selectedGroup = map();
  else if (state.view === "literature") libraryView();
  else if (state.view === "implications") explorer();
  else originList();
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
  const anchor = takeAnchor();
  if (anchor) {
    const button = chart.querySelector('[data-group="' + anchor.group + '"]');
    if (button) {
      chart.scrollTop += (button.getBoundingClientRect().top - anchor.y) / pageScale();
      button.focus({ preventScroll: true });
    }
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

// The opening words. Closed, one line stays. The choice is remembered.
function showIntro(open) {
  $("#introText").hidden = !open;
  $("#introShort").hidden = open;
  $("#introToggle").textContent = open ? "Close" : "About this atlas";
  $("#introToggle").setAttribute("aria-expanded", String(open));
}
$("#introToggle").onclick = () => {
  const open = $("#introText").hidden;
  showIntro(open);
  prefs.setItem("intro", open ? "open" : "closed");
};
$("#more").onclick = $("#help").onclick;
showIntro(prefs.getItem("intro") !== "closed");

showNews(
  (prefs.getItem("news") || (stacked() ? "closed" : "open")) === "open",
);
try {
  useSite(await (await fetch(data("site.json"))).json());
  render();
  globalThis.addEventListener("hashchange", render);
} catch (err) {
  chart.textContent = "Could not load the atlas. " + err.message;
  throw err;
}

await startNews();
