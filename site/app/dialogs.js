// The dialog window and what opens in it: source notes, the reading guide and the search. Also the hover text.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import { guide as guideText, guideSources } from "../data/guide.js";
import {
  $, button, content, controls, data, describe, dialog, div, el, go, hint, link, literatureTag, reference,
  sourceName, sources, state, title,
} from "./core.js";
import { statusLabels } from "../data/literature.js";
import { principles, references, rows } from "../data/catalog.js";
import { glyph } from "./art.js";
import { pageScale } from "./panels.js";

const tip = $("#tip");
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

export function modal(name, cls = "") {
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
export async function note(key) {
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
export function refs(keys) {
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
// Names are compared without accents, capitals, hyphens, raised and lowered digits, or curly quotes.
export const plain = (text) =>
  text.normalize("NFKD").replace(/\p{M}/gu, "").toLowerCase()
    .replaceAll("♯", "#").replaceAll("’", "'").replace(/[\s\-‐–·]+/g, " ").trim();
// How well the name or code of an entry fits a query that went through plain(). Lower is better: the whole name or
// code, a name that starts with the word, one that starts with these letters, the word inside a name, the letters
// inside a name. Infinity when neither the name nor the code has it. Landmarks show no code.
export function nameRank(item, q) {
  const name = plain(item.name), code = item.shape ? plain(item.id) : name;
  if (name === q || code === q) return 0;
  if ((name + " ").startsWith(q + " ")) return 1;
  if (name.startsWith(q) || code.startsWith(q)) return 2;
  if ((" " + name + " ").includes(" " + q + " ")) return 3;
  return name.includes(q) || code.includes(q) ? 4 : Infinity;
}
// The texts of an entry besides its name, each with the words that say where a match was found.
function texts(item) {
  const list = [
    ["short label", item.hint],
    ["in the question", item.summary],
    ["in the statement", item.statement],
    ["in the definition", item.definition],
    ["in the reflection text", item.reflection],
  ];
  for (const r of item.ranges || []) {
    const open = r.kind === "goal" ? "open " : "";
    list.push(
      [`in the ${open}upper bound`, [title(r.top), r.upper].join(" ")],
      [`in the ${open}lower bound`, [r.bottom && title(r.bottom), r.lower].join(" ")],
      ["in the notes on the bounds", [r.label, r.audit].join(" ")],
    );
  }
  list.push(
    ["in the author line", item.by],
    ["topic", item.topic],
    ["status", statusLabels[item.status]],
    ["in the further claim", [statusLabels[item.extra?.status], item.extra?.text].join(" ")],
  );
  return list;
}
// Names first. Then the entries that have the words elsewhere, each with the place. Equal matches keep the order of
// the data, which is also the order without a query.
export function search(query) {
  const q = plain(query), all = [...principles, ...rows];
  if (!q) return all.map((item) => ({ item }));
  const hits = [];
  for (const item of all) {
    const rank = nameRank(item, q);
    if (rank < Infinity) {
      hits.push({ item, rank });
      continue;
    }
    // The address calls a landmark by a short code, such as wc. It counts when typed in full.
    if (item.id.toLowerCase() === q) {
      hits.push({ item, rank: 5, reason: "short code" });
      continue;
    }
    const found = texts(item).find(([, text]) => text && plain(text).includes(q));
    if (found) hits.push({ item, rank: 6, reason: found[0] });
  }
  return hits.sort((a, b) => a.rank - b.rank);
}
function find() {
  modal("Find a principle or cardinal");
  const input = el("input"), list = div();
  input.placeholder = "Name, abbreviation or keyword";
  input.setAttribute("aria-label", "Search the atlas");
  content.append(input, list);
  function results() {
    list.replaceChildren();
    for (const { item, reason } of search(input.value)) {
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
      const kind = item.status ? statusLabels[item.status] : item.shape ? sourceName(item) : "Landmark";
      b.append(
        el("span", "", item.shape ? describe(item) : item.name),
        el("small", "", reason ? reason + " · " + kind : kind),
      );
      if (item.status) b.prepend(literatureTag());
      list.append(b);
    }
    if (!list.children.length) list.textContent = "No matching entry.";
    content.scrollTop = 0;
  }
  input.oninput = results;
  input.onkeydown = (e) => {
    if (e.key !== "Enter" || e.isComposing) return;
    // Otherwise the same key press also reaches the button that gets the focus when the dialog closes.
    e.preventDefault();
    list.firstElementChild?.click();
  };
  results();
  input.focus();
}

$("#find").onclick = find;
$("#help").onclick = guide;
document.addEventListener("keydown", (e) => {
  if (e.key === "/" && e.target?.tagName !== "INPUT" && !dialog.open && !e.metaKey && !e.ctrlKey) {
    e.preventDefault();
    find();
  }
});
