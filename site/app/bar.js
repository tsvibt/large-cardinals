// The tabs, the controls above the chart, and the key.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, arrowKinds, badge, button, controls, div, el, escapeCloses, explore, go, hint, ids, labels, leanFiles, link, literatureTag,
  openReports, prefs, sourceScopes, state, toggleFamily, views, forms, hiddenForms,
} from "./core.js";
import { conclusions } from "./inference.js";
import { kinds } from "./relations.js";
import { formOf, groups, inScope, ofClass } from "./layout.js";
import { principles } from "../data/catalog.js";
import { glyphKey, glyphNote, icon } from "./art.js";
import { classOf, classTag, leanTag, leanWords, noLean, spokenClass } from "./record.js";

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

// The key. It explains every mark of the map once, whether or not the map shows it now.
const evidenceMeaning = {
  paper: "a written argument, drafts included",
  lean: "reported as checked in Lean",
  goal: "an open question",
};
const statusMeaning = {
  published: "the cited result is published",
  claim: "a manuscript claims a proof",
  announced: "announced, or argued only in outline",
  conjecture: "stated as a conjecture",
  question: "asked as a question",
  issue: "the printed text has an error or a gap",
};
const consequenceMeaning = {
  Con: "the principle implies that the theory at the weaker end is consistent",
  "R₁": "the principle implies Σ₁ reflection for that theory: what it proves to exist by a computable test does exist",
  "R₂": "the principle implies Π⁰₂ reflection for that theory: what it proves of the form “for every number there is one such that …” is true",
  "⊬": "the theory at the weaker end does not prove the principle",
};

// The samples are drawn with the map's own pins, so they change with the map.
function samplePin(kind, type = "") {
  const sample = el("span", "samplePin " + kind);
  sample.append(el("i", "pin " + type));
  return sample;
}
function sampleBar(kind) {
  const sample = el("span", "sampleBar " + kind), top = el("i", "pin"), bottom = el("i", "pin");
  top.style.top = "0";
  bottom.style.top = "100%";
  sample.append(el("i", "stem"), top, bottom);
  return sample;
}
function barKey() {
  const key = div("barKey"), ends = div("barEnds");
  const ways = ["this assumption proves it", "it proves consistency or reflection for this, as the tag says"];
  if (state.reverse) ways.reverse();
  for (const [i, place] of ["top: ", "bottom: "].entries()) {
    const end = el("span", "", ways[i]);
    end.prepend(el("b", "", place));
    ends.append(end);
  }
  key.append(sampleBar("paper"), ends);
  return key;
}
function keyItem(sample, name, meaning) {
  const item = div("keyItem"), text = el("span", "", (name && meaning ? ": " : "") + meaning);
  if (/^\w+\^\d_\d$/.test(name)) text.prepend(...classOf(name));
  else if (name) text.prepend(el("b", "", name));
  const place = el("span", "keySample");
  place.append(sample);
  item.append(place, text);
  return item;
}
function section(name, cls, ...items) {
  const part = div("keyPart " + cls);
  part.append(el("h3", "", name), ...items);
  return part;
}

function classSample() {
  const [tag] = classTag("F");
  tag.classList.add("classSample");
  return tag;
}

// What the part “Lean” of a panel opens with. The colors and the tick stand for bounds only.
function leanKey() {
  const lines = Object.entries(leanWords).map(([word, [name, meaning]]) => {
    const line = el("p");
    line.append(el("b", "", name), ...(word === "partly formalized" ? leanTag(principles.find((p) => leanTag(p.id).length)?.id) : []), el("span", "", ": " + meaning));
    return line;
  });
  const none = el("p");
  none.append(el("b", "", noLean.replace(/\.$/, "")), el("span", "", ": no theorem about this principle is recorded."));
  const box = div("leanLines");
  box.append(...lines, none);
  return [box, el("p", "", "The panel of a principle says which of these holds, under its name and in the part “Lean”. The list and the search show the small frame. The green squares, the button Lean and the tick are for bounds only.")];
}

function mapKey() {
  const key = div("keyColumns"), statuses = div("keyStatuses"), signs = div();
  statuses.append(
    keyItem(literatureTag(), "", "from the literature, framed by its status; the others are from this project"),
    ...Object.entries(statusMeaning).map(([status, meaning]) => keyItem(badge(status), "", meaning)),
    keyItem(el("span", "badge mixedSample", "Mixed"), "", "a box with entries of different status"),
  );
  signs.append(
    keyItem(el("span", "questionMark", "?"), "", "on a LIT tab: also a conjecture"),
    keyItem(el("span", "issueMark", "!"), "", "on a LIT tab: also an issue in the text"),
    ...Object.entries(consequenceMeaning).map(([tag, meaning]) => keyItem(el("b", "tagSample", tag), "", meaning)),
    keyItem(el("b", "countSample", "×3"), "", "three entries with the same bars share a box; they need not be equivalent"),
    keyItem(el("b", "foldSample", "+4"), "", "four variants of this cardinal are folded away; press to show them"),
    keyItem(el("span", "hatchSample", "↝"), "", "off scale: placed by topic, and its height means nothing"),
    keyItem(classSample(), "", "the form of a statement as written: Π begins with “for all” and Σ with “there is”. The lower number counts the unbounded quantifiers that alternate. The raised 0 says that they range over finite objects, and 1 over infinite sets"),
  );
  const glyphs = div("glyphLines");
  for (const { title, lines } of glyphKey(principles.some((p) => p.features.beautiful))) {
    const group = div("glyphGroup");
    group.append(el("h4", "", title));
    for (const { samples, name, meaning } of lines) {
      const sample = el("span", "glyphSample");
      sample.append(...samples);
      group.append(keyItem(sample, name, meaning));
    }
    glyphs.append(group);
  }
  key.append(
    section("Glyphs of the principles", "keyGlyphs", glyphs, el("p", "", glyphNote)),
    section(
      "How to read a bar",
      "keyBars",
      barKey(),
      el("p", "", "The two ends are separate claims. Nothing is claimed about the levels between them. " +
        (state.reverse ? "Lower" : "Higher") + " on the map means a stronger assumption. The distance has no meaning."),
      keyItem(samplePin("paper", "conditional"), "Hollow end", "needs something that is not proved there"),
      keyItem(samplePin("paper", "checked"), "Tick", "the bound at this end is checked, by a second AI reader or in Lean"),
      keyItem(samplePin("paper", "exact"), "Double ring", "equivalent to consistency or reflection at this level"),
      keyItem(samplePin("paper", "solo"), "Short cap", "proved from this; no lower end is known here"),
      keyItem(samplePin("paper mini"), "Small dot beside a name", "an end of a bar of the selected entry"),
    ),
    section("Colors", "keyColors", ...controls.map((kind) =>
      keyItem(samplePin(kind), labels[kind], evidenceMeaning[kind])), ...(leanFiles ? [link("All Lean files on GitHub", leanFiles)] : [])),
    section("Marks", "keyMarks", statuses, signs),
    section("Work in Lean", "keyLean", ...leanKey()),
    section(
      "Arrows",
      "keyArrows",
      ...arrowKinds.map((kind) => edgeButton(kind)),
      el("p", "", "An arrow goes from a cardinal to one that it implies, or that it gives a proper class of, inside Vκ or in V. The map draws a selection of them. Press a kind to hide or show it."),
    ),
  );
  $("#mapKey").replaceChildren(key);
}

// The key is closed until somebody presses its button. On a phone it takes the filters with it, and bar.css hides them.
let keyOpen = false;
function showKey(open) {
  keyOpen = open;
  $("#mapKey").hidden = !open;
  $(".bar").classList.toggle("folded", !open);
  $("#keyToggle").setAttribute("aria-expanded", String(open));
  escapeCloses(closeKey, open);
  keyEnd();
}
function closeKey() {
  showKey(false);
  $("#keyToggle").focus({ preventScroll: true });
}
$("#keyToggle").onclick = () => showKey(!keyOpen);
// A key that is taller than its frame fades out at the lower edge until its end is reached.
function keyEnd() {
  const frame = $("#mapKey");
  frame.classList.toggle("more", frame.scrollHeight - frame.clientHeight - frame.scrollTop > 2);
}
$("#mapKey").onscroll = keyEnd;
new ResizeObserver(keyEnd).observe($("#mapKey"));
showKey(false);

// What is filtered away, in words, for a phone, where the filters are behind the button.
function chosenFilters() {
  const line = $("#chosenFilters");
  line.replaceChildren();
  if (state.view !== "map") return;
  if (state.scope !== "all") line.append(el("span", "", sourceScopes[state.scope]));
  if (!["literature", "review"].includes(state.scope) && state.enabled.length < controls.length) {
    for (const kind of state.enabled) {
      const item = el("span", kind, labels[kind]);
      item.prepend(el("i", "key"));
      line.append(item);
    }
  }
  const offered = formsOf(mapped()), shown = offered.filter((form) => state.classes.includes(form));
  if (shown.length < offered.length) {
    for (const form of shown) {
      const item = el("span", "chosenClass");
      item.append(...formLabel(form));
      line.append(item);
    }
  }
}

export function toolbar() {
  const onMap = state.view === "map";
  if (!onMap && keyOpen) showKey(false);
  $("#keyToggle").hidden = !onMap;
  if (onMap) mapKey();
  keyEnd();
  chosenFilters();
  const fold = $("#fold");
  fold.hidden = !onMap;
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
  if (!onMap) return;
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
  } else evidenceButtons();
  classButtons(mapped());
}

// The selected entry stays selected while the filters show it. Otherwise the first one that they show is selected, and a
// cardinal if they show none.
function stillChosen(enabled, classes) {
  const shown = (p) => inScope(p, state.scope) && ofClass(p, classes) && p.ranges.some((r) => enabled.includes(r.kind));
  const chosen = ids[state.id];
  return chosen.shape && !shown(chosen) ? { id: principles.find(shown)?.id ?? chosen.ranges[0]?.top ?? "h", tab: "bounds" } : {};
}
export const nothingLeft = () => el("p", "nothingLeft", "No principle passes all the filters above.");

// The filter by the class of the statement: one button for each class among the entries of this view, and one that brings
// all of them back.
const mapped = () => principles.filter((p) => p.ranges.length && inScope(p, state.scope));
const formsOf = (list) => forms.filter((form) => list.some((p) => formOf(p) === form));
const formLabel = (form) => form === "none" ? [el("span", "", "none")] : classOf(form);
export function classButtons(list) {
  const offered = formsOf(list), group = div("classes");
  if (offered.length < 2) return;
  const show = (classes) => {
    prefs.setItem("hiddenClasses", hiddenForms(classes));
    go({ classes, ...stillChosen(state.enabled, classes) });
  };
  const whole = offered.every((form) => state.classes.includes(form));
  group.setAttribute("role", "group");
  group.setAttribute("aria-label", "Form of the statement");
  for (const form of offered) {
    const b = button("", (event) => {
      if (event?.shiftKey) return show([form]);
      const classes = forms.filter((x) => state.classes.includes(x) !== (x === form));
      show(offered.some((x) => classes.includes(x)) ? classes : forms);
    }, "classButton");
    b.append(...formLabel(form));
    const n = list.filter((p) => formOf(p) === form).length, entries = n + (n === 1 ? " entry" : " entries");
    hint(b, (form === "none" ? "No form recorded" : spokenClass(form)) + " · " + entries + "\nPress to hide or show. With Shift: only these.");
    b.setAttribute("aria-pressed", state.classes.includes(form));
    group.append(b);
  }
  // Always there, so that nothing moves when the first class goes off. It rests while there is nothing to bring back.
  const all = hint(button("All", () => whole || show(forms), "allClasses"), "Show every form of statement");
  all.setAttribute("aria-disabled", whole);
  group.append(all);
  $("#layers").append(group);
}

// The evidence filters, for the map and for the list of the project's principles.
export function evidenceButtons() {
  const group = div("evidence");
  group.setAttribute("role", "group");
  group.setAttribute("aria-label", "Evidence");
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
      go({ enabled: set, ...stillChosen(set, state.classes) });
    }, k);
    b.prepend(el("i", "key"));
    hint(b, labels[k] + " · " + evidence[k]);
    b.setAttribute("aria-pressed", state.enabled.includes(k));
    group.append(b);
  }
  $("#layers").append(group);
}

// Explains one kind of arrow, and shows or hides it.
function edgeButton(kind) {
  const b = button(kinds[kind], () => {
    const activeArrows = arrowKinds.filter((k) => state.activeArrows.includes(k) !== (kind === k));
    if (state.view === "map") prefs.setItem("arrows", activeArrows.map((k) => k[0]).join("") || "-");
    go({ activeArrows });
  }, "edgeKey " + kind);
  b.prepend(el("b", "", "↳"));
  b.setAttribute("aria-pressed", state.activeArrows.includes(kind));
  return b;
}
// For the list of implications. On the map they are in the key.
export function edgeButtons() {
  $("#arrows").append(...arrowKinds.map((kind) => edgeButton(kind)));
}
