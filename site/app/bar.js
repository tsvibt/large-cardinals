// The tabs, the controls above the chart, and the keys.
// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site, and split by view, by Claude
// (claude-opus-5-6).
import {
  $, arrowKinds, button, controls, div, el, explore, go, hint, ids, labels, literatureTag, openReports, prefs,
  sourceScopes, state, toggleFamily, views,
} from "./core.js";
import { conclusions } from "./inference.js";
import { kinds } from "./relations.js";
import { statusLabels } from "../data/literature.js";
import { arrange, consequence, families, groups, inScope } from "./layout.js";
import { principles } from "../data/catalog.js";
import { glyph, icon } from "./art.js";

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

// The key. It explains only the marks that the map shows now, and it writes each meaning out.
const evidenceMeaning = {
  paper: "a written argument, drafts included",
  lean: "reported as checked in Lean",
  goal: "an open question",
};
const evidenceShape = { paper: "Blue circle", lean: "Green square", goal: "Amber diamond" };
const consequenceMeaning = {
  Con: ["consistency", "no contradiction can be derived"],
  "R₁": ["Σ₁ reflection", "provable statements that some number exists are true"],
  "R₂": ["Π⁰₂ reflection", "provable statements “for every number there is a number such that …” are true"],
  "⊬": ["", "not provable in the theory at the lower end"],
};
const frameMeaning = {
  published: "the cited result is published",
  claim: "a manuscript claims a proof",
  announced: "announced, or argued only in outline",
};
const shapeMeaning = [
  ["Regular icon", "a short rule", (shape) => !["wave", "wave2", "petal", "lump"].includes(shape)],
  ["Rippled icon", "more rules that interact", (shape) => ["wave", "wave2", "petal"].includes(shape)],
  ["Irregular icon", "close to building finite pieces of models", (shape) => shape === "lump"],
];

// What the map shows with the present filters and folds.
function onScreen() {
  const { shown, lanes } = arrange(state);
  const boxes = lanes.flat();
  const ranges = boxes.flatMap(({ p, ranges }) => ranges.map((r) => ({ ...r, consequence: consequence(p, r) })));
  const members = boxes.flatMap((box) => box.members);
  const singles = boxes.filter((box) => box.members.length === 1).map((box) => box.p);
  return {
    shown, boxes, ranges, singles,
    bar: ranges.find((r) => r.bottom && r.bottom !== r.top),
    kinds: controls.filter((kind) => ranges.some((r) => r.kind === kind)),
    project: members.find((p) => p.id === "F") ?? members.find((p) => !p.status),
    literature: members.some((p) => p.status),
    count: boxes.find((box) => box.members.length > 1)?.members.length,
  };
}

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
function barKey(kind) {
  const key = div("barKey"), ends = div("barEnds");
  const proves = ["this assumption proves it"], implies = ["it implies consistency or reflection of this"];
  for (const [place, text] of [["top: ", state.reverse ? implies : proves], ["bottom: ", state.reverse ? proves : implies]]) {
    const end = el("span", "", text[0]);
    end.prepend(el("b", "", place));
    ends.append(end);
  }
  key.append(sampleBar(kind), ends);
  return key;
}
function keyItem(sample, name, meaning) {
  const item = div("keyItem"), text = el("span", "", (name ? ": " : "") + meaning);
  if (name) text.prepend(el("b", "", name));
  const place = el("span", "keySample");
  place.append(sample);
  item.append(place, text);
  return item;
}
function section(name, ...items) {
  const part = div("keyPart");
  part.append(el("h3", "", name), ...items);
  return part;
}

function mapKey() {
  const frame = $("#mapKey"), brief = $("#briefKey"), key = div("keyColumns");
  frame.replaceChildren(key);
  brief.replaceChildren();
  frame.hidden = $("#keyHead").hidden = state.view !== "map";
  if (frame.hidden) return;
  const { shown, boxes, ranges, singles, bar, kinds, project, literature, count } = onScreen();
  const has = (test) => ranges.find(test);
  const outside = boxes.filter((box) => box.p.status);
  const frames = outside.map((box) => new Set(box.members.map((p) => p.status)));
  const framed = Object.keys(frameMeaning).filter((name) => frames.some((set) => set.size === 1 && set.has(name)));
  const extra = (name) => outside.some((box) => box.members.some((p) => p.extra?.status === name));
  const projectSample = () => {
    const sample = el("span", "plainSample", project.id);
    sample.prepend(glyph(project.shape, 20));
    return sample;
  };

  if (bar) brief.append(barKey(bar.kind));
  else for (const kind of kinds) brief.append(keyItem(samplePin(kind), "", evidenceMeaning[kind]));
  // Project against literature, the frames and the arrows. bar.css shows as much as there is room for.
  const marks = div("briefMarks"), sources = div("briefGroup"), arrows = div("briefGroup briefArrows");
  if (project) sources.append(keyItem(projectSample(), "", "project"));
  if (literature) {
    const item = keyItem(literatureTag(), "", "literature");
    item.classList.add("briefLiterature");
    sources.append(item, ...framed.map((name) => el("span", "badge lit-" + name, statusLabels[name])));
  }
  arrows.append(...arrowKinds.map((kind) => edgeButton(kind, "briefArrow")));
  for (const [name, mark, sign, meaning] of [
    ["conjecture", "questionMark", "?", "also a conjecture"], ["issue", "issueMark", "!", "gap in the cited proof"],
  ]) {
    if (!extra(name)) continue;
    const item = keyItem(el("span", mark, sign), "", meaning);
    item.classList.add("briefSign");
    arrows.append(item);
  }
  marks.append(sources, arrows);
  brief.append(marks);

  const bars = section("Bars");
  if (bar) bars.append(barKey(bar.kind), el("p", "", "The two ends are separate claims. Nothing is claimed about the levels between them."));
  for (const kind of kinds) bars.append(keyItem(samplePin(kind), evidenceShape[kind], evidenceMeaning[kind]));
  const conditional = has((r) => r.conditional), review = has((r) => r.review), exact = has((r) => r.exact), solo = has((r) => !r.bottom);
  if (conditional) bars.append(keyItem(samplePin(conditional.kind, "conditional"), "Hollow end", "needs something that is not proved there"));
  if (review) bars.append(keyItem(samplePin(review.kind, "review"), "Tick", "a recorded review or audit; the panel says of what"));
  if (exact) bars.append(keyItem(samplePin(exact.kind, "exact"), "Double ring", "equivalent to consistency or reflection at this level"));
  if (solo) bars.append(keyItem(samplePin(solo.kind, "solo"), "Short cap", "proved from this; no lower end is shown"));
  key.append(bars);

  const tags = Object.keys(consequenceMeaning).filter((tag) => has((r) => r.consequence === tag));
  if (tags.length) {
    key.append(section(
      "What is implied at the lower end",
      ...tags.map((tag) => keyItem(el("b", "tagSample", tag), ...consequenceMeaning[tag])),
      el("p", "", "Derived and provable mean: from the theory at the lower end."),
    ));
  }

  const entries = section("Entries");
  if (project) entries.append(keyItem(projectSample(), "", "an entry of this project"));
  if (literature) entries.append(keyItem(literatureTag(), "", "from the literature"));
  if (count) {
    entries.append(keyItem(el("b", "countSample", "×" + count), "", "entries whose bars look the same share a box; they need not be equivalent"));
  }
  const shapes = shapeMeaning.flatMap(([name, meaning, fits]) => {
    const p = singles.find((p) => fits(p.shape));
    return p ? [keyItem(glyph(p.shape, 20), name, meaning)] : [];
  });
  if (shapes.length) entries.append(...shapes, el("p", "", "The shape is a judgment about the rule, not about strength or proof."));
  key.append(entries);

  if (literature) {
    const status = section("Frames of literature entries");
    status.classList.add("statusKey");
    for (const name of framed) {
      status.append(keyItem(el("span", "badge lit-" + name, statusLabels[name]), "", frameMeaning[name]));
    }
    if (frames.some((set) => set.size > 1)) {
      status.append(keyItem(el("span", "badge mixedSample", "Mixed"), "", "entries with different statuses in one box"));
    }
    if (extra("conjecture")) {
      status.append(keyItem(el("span", "questionMark", "?"), "", "the source also states a conjecture; the frame is about the bound drawn here"));
    }
    if (extra("issue")) status.append(keyItem(el("span", "issueMark", "!"), "", "a gap affects a step of the cited proof"));
    key.append(status);
  }

  const places = section("Places on the map",
    el("p", "", (state.reverse ? "Lower" : "Higher") + " means a stronger assumption. The spacing has no numerical meaning."),
    el("p", "", "Left to right is only the order from a narrow range on paper to a wide one" + (solo ? ", then entries with an upper end only." : ".")));
  const family = (open) => shown.find((r) => families[r.id] && state.open.includes(r.id) === open);
  const folded = family(false), unfolded = family(true);
  if (folded) places.append(keyItem(el("b", "foldSample", "+" + families[folded.id].length), "", "number of variants of this cardinal that are not shown"));
  if (unfolded) places.append(keyItem(el("b", "foldSample", "−" + families[unfolded.id].length), "", "number of variants shown beside this cardinal"));
  if (shown.some((r) => r.side)) {
    places.append(keyItem(el("span", "hatchSample", "↝"), "Off scale", "hatched rows are placed by topic; their height means nothing"));
  }
  const end = ids[state.id].ranges?.find((r) => state.enabled.includes(r.kind));
  if (end) places.append(keyItem(samplePin(end.kind + " mini"), "", "beside a cardinal: an end of a bar of " + state.id));
  key.append(places);
}

// Folded, the key is one line, and on a narrow screen it takes the filters with it. bar.css does the hiding.
// The choice is remembered, except on a narrow screen, where an open key would cover the first screen.
const narrow = () => document.body?.clientWidth <= 775;
function showKey(open) {
  $(".bar").classList.toggle("folded", !open);
  $("#keyToggle").setAttribute("aria-expanded", String(open));
}
let keyOpen = !narrow() && prefs.getItem("key") === "open";
showKey(keyOpen);
$("#keyToggle").onclick = () => {
  keyOpen = !keyOpen;
  if (!narrow()) prefs.setItem("key", keyOpen ? "open" : "closed");
  showKey(keyOpen);
};
// A key that is taller than its frame fades out at the lower edge until its end is reached.
function keyEnd() {
  const frame = $("#mapKey");
  frame.classList.toggle("more", frame.scrollHeight - frame.clientHeight - frame.scrollTop > 2);
}
$("#mapKey").onscroll = keyEnd;
new ResizeObserver(keyEnd).observe($("#mapKey"));

// The chosen source and evidence in words, for the folded bar on a narrow screen.
function chosenFilters() {
  const line = $("#chosenFilters");
  line.replaceChildren(el("span", "", sourceScopes[state.scope]));
  if (["literature", "review"].includes(state.scope)) return;
  if (state.enabled.length === controls.length) {
    line.append(el("span", "", "· all evidence"));
    return;
  }
  for (const kind of state.enabled) {
    const item = el("span", kind, labels[kind]);
    item.prepend(el("i", "key"));
    line.append(item);
  }
}

export function toolbar() {
  mapKey();
  keyEnd();
  chosenFilters();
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
  evidenceButtons();
}

// The evidence filters, for the map and for the list of the project's principles.
export function evidenceButtons() {
  const layers = $("#layers");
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

// Explains one kind of arrow, and shows or hides it.
function edgeButton(kind, cls = "") {
  const b = button(kinds[kind], () => {
    const activeArrows = arrowKinds.filter((k) => state.activeArrows.includes(k) !== (kind === k));
    if (state.view === "map") prefs.setItem("arrows", activeArrows.map((k) => k[0]).join("") || "-");
    go({ activeArrows });
  }, (cls + " edgeKey " + kind).trim());
  b.prepend(el("b", "", "↳"));
  b.setAttribute("aria-pressed", state.activeArrows.includes(kind));
  return b;
}
export function edgeButtons() {
  $("#arrows").append(...arrowKinds.map((kind) => edgeButton(kind)));
  if (state.view !== "map") return;
  $("#arrows").append(el(
    "p",
    "arrowNote",
    "An arrow goes from a cardinal to one that it implies, or that it gives a proper class of, inside Vκ or in V. The map draws a selection of them.",
  ));
}
