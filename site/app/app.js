// Starts the atlas and draws it again at every change of the address.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { $, chart, data, detail, follow, prefs, stacked, state, takeAnchor, title, useSite } from "./core.js";
import { toolbar } from "./bar.js";
import { map } from "./map.js";
import { explorer } from "./implications.js";
import { originList } from "./origins.js";
import { inspect } from "./selection.js";
import { strip } from "./strip.js";
import { libraryView } from "./library.js";
import { showNews, startNews } from "./news.js";
import { pageScale } from "./panels.js";

// Whether the last press was on the map. Then the map already shows what was pressed, and need not move.
let onMap = false;
document.addEventListener("click", (event) => {
  onMap = !!event.target.closest?.("#chart .plot, .groupEntry");
}, true);

// Drawing replaces the element that has the keyboard focus. Give the focus to the one drawn in its place, or to the
// panel when the pressed link was there and is gone.
function keepFocus() {
  const old = document.activeElement;
  if (!old?.closest?.("main")) return () => {};
  const name = (e) => e.getAttribute("aria-label") || e.textContent;
  const sort = old.tagName + (old.classList[0] ? "." + CSS.escape(old.classList[0]) : "");
  const wanted = name(old), inPanel = detail.contains(old);
  return () => {
    if (old.isConnected) return;
    const same = [...$("main").querySelectorAll(sort)].filter((e) => name(e) === wanted);
    (same.find((e) => detail.contains(e) === inPanel) ?? (inPanel ? detail : same[0]))?.focus({ preventScroll: true });
  };
}

function render() {
  const old = follow();
  const refocus = keepFocus(), chartTop = chart.getBoundingClientRect().top;
  const pressed = onMap && stacked() && state.view === "map";
  onMap = false;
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
  strip();
  refocus();
  document.title = title(state.id) + " · Large cardinal atlas";
  if (state.view === "implications" && state.tab !== "catalogue") {
    chart.scrollTop = 0;
    return;
  }
  if (state.view === "literature" && (old.view !== state.view || old.status !== state.status)) {
    chart.scrollTop = 0;
  } else if (old.view === state.view) {
    chart.scrollLeft = x;
    // The strip over the chart may have become taller or lower. The rows stay where they were on the screen.
    const shift = (chart.getBoundingClientRect().top - chartTop) / pageScale();
    chart.scrollTop = old.reverse === state.reverse ? y + shift : 0;
  }
  const anchor = takeAnchor();
  if (anchor) {
    const button = chart.querySelector('[data-group="' + anchor.group + '"]');
    if (button) {
      chart.scrollTop += (button.getBoundingClientRect().top - anchor.y) / pageScale();
      button.focus({ preventScroll: true });
    }
  } else if (pressed) return;
  else if (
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
