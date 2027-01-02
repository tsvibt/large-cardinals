// Exercise the actual app with an in-memory DOM stub. This does not test layout.
// Started by run.py. The arguments are a preview address and the address of an empty folder. The modules are fetched into it first,
// so what runs is the built site. Written by OpenAI Codex (GPT model), 29-31 December 2026 as verify.js.
// Ported to the static site by Claude (claude-opus-5-6): new addresses, prefixed storage keys, sources that may have no
// text yet, reading pages that may be missing, and three checks at the end.
const base = Deno.args[0];
const serve = globalThis.fetch;
const folder = Deno.args[1];
const local = new URL(folder + "/");
async function collect(name, done = new Set()) {
  if (done.has(name)) return;
  done.add(name);
  const response = await serve(base + name);
  if (!response.ok) throw Error(name + " is not served");
  const text = await response.text();
  const file = new URL(name, local);
  await Deno.mkdir(new URL(".", file), { recursive: true });
  await Deno.writeTextFile(file, text);
  for (const [, next] of text.matchAll(/^(?:import|export)\b[^;]*?\bfrom\s+"([^"]+)"/gm)) {
    await collect(new URL(next, file).href.slice(local.href.length), done);
  }
}
const module = (name) => import(new URL(name, local));
for (const name of ["app/app.js", "app/zoom.js"]) await collect(name);
const { literature, literatureReferences, statusLabels, projectVariants, reviewIds, reviewGroups } = await module("data/literature.js");
const { origins, principles, references, rows } = await module("data/catalog.js");
const { findings } = await module("data/news.js");
const { compose, conclusions, premises } = await module("app/inference.js");
const { arrange, groups } = await module("app/layout.js");
const { kinds, relations, visibleEdges } = await module("app/relations.js");
const { features, glyph, glyphKey, outlineOf } = await module("app/art.js");
const { sources, pages, news: slugs, records: recordIndex } = await (await serve(base + "data/site.json")).json();
function check(v, msg) {
  if (!v) throw Error(msg);
}
const index = rows.map((r) => r.id);
const entries = [...index, ...principles.map((p) => p.id)];
check(new Set(entries).size === entries.length, "duplicate IDs");
for (const row of rows) {
  for (const [to] of row.links) check(index.indexOf(to) > index.indexOf(row.id), to);
  for (const k of row.refs) check(sources[k] || references[k], k);
}
for (const p of principles) {
  check(sources[p.source] || references[p.source], p.source);
  for (const r of p.ranges) {
    check(index.includes(r.top) && (!r.bottom || index.indexOf(r.bottom) >= index.indexOf(r.top)), p.id);
    for (const k of r.refs) check(sources[k] || references[k], k);
  }
  check(origins.some(([a, b]) => a === p.id || b === p.id), p.id);
}
for (const [a, b, , , k] of origins) {
  check(
    (a === "Embedding application" || entries.includes(a)) && entries.includes(b) &&
      (sources[k] || references[k]),
    k,
  );
}
class Stub {
  constructor(tag) {
    this.value = "";
    this.tag = tag;
    this.style = { setProperty: (k, v) => this.style[k] = v };
    this.dataset = {};
    this.children = [];
    this.attributes = {};
    this.scrollLeft = this.scrollTop = 0;
    this.classList = {
      add: (c) => this.className += " " + c,
      remove: (c) => this.className = this.className.split(" ").filter((s) => s !== c).join(" "),
      toggle: () => {},
      contains: (c) => this.className?.split(" ").includes(c),
    };
  }
  append(...kids) {
    this.children.push(...kids);
  }
  appendChild(kid) {
    this.children.push(kid);
  }
  prepend(...kids) {
    this.children.unshift(...kids);
  }
  replaceChildren(...kids) {
    this.children = kids;
  }
  setAttribute(k, v) {
    this.attributes[k] = v;
    if (k === "class") this.className = v;
  }
  addEventListener() {}
  setPointerCapture(id) {
    this.capture = id;
  }
  getBoundingClientRect() {
    return { top: 0, left: 0, bottom: 10, right: 10, height: 10, width: this.width ?? 10 };
  }
  all() {
    return [this, ...this.children.flatMap((x) => x.all())];
  }
  matches(q) {
    return q.split(",").some((s) => s.slice(1).split(".").every((c) => this.classList.contains(c)));
  }
  querySelector(q) {
    return this.all().find((c) => c.matches(q));
  }
  querySelectorAll(q) {
    return this.all().filter((c) => c.matches(q));
  }
  removeAttribute(k) {
    delete this.attributes[k];
  }
  closest() {
    return null; // the stub has no parents
  }
  showModal() {
    this.open = true;
  }
  close() {
    this.open = false;
  }
  focus() {}
  scrollIntoView() {}
}
const nodes = {};
const $ = (q) => nodes[q] ??= new Stub(q);
$("main").append($("#workspace"), $(".splitter"), $("#detail"), $("#newsSplitter"), $("#news"));
// What earlier versions kept. The news was open then, and nobody may have chosen that.
const storage = new Map([["cardinals:news", "open"], ["cardinals:key", "open"]]), events = {}, resized = [], typed = [];
Object.defineProperty(globalThis, "localStorage", {
  value: { getItem: (k) => storage.get(k), setItem: (k, v) => storage.set(k, v), removeItem: (k) => storage.delete(k) },
});
const body = Object.assign(new Stub("body"), { clientWidth: 1440 });
Object.assign(globalThis, {
  ResizeObserver: class {
    constructor(fn) {
      resized.push(fn);
    }
    observe() {}
  },
  document: {
    body,
    querySelector: $,
    createElement: (tag) => new Stub(tag),
    createElementNS: (_, tag) => new Stub(tag),
    createTextNode: (text) => Object.assign(new Stub("#text"), { textContent: text }),
    addEventListener: (name, fn) => name === "keydown" && typed.push(fn),
  },

  location: { hash: "#literature/GT/bounds/down/plg/-/dra/review/review" },
  matchMedia: () => ({ matches: false }),
  fetch: (url) => serve(base + String(url).slice(local.href.length)),
  history: { replaceState: (_, __, address) => location.hash = address },
  addEventListener: (name, fn) => events[name] = fn,
});
const escape = () => typed.forEach((fn) => fn({ key: "Escape" }));
await module("app/app.js");
const chart = $("#chart");
const query = (c) => chart.all().filter((n) => n.matches(c));
const headIds = (head) => head.dataset.members?.split(" ") ?? [head.children[1].textContent];
function checkHeads(expected, message) {
  const actual = query(".head").flatMap(headIds);
  check(actual.length === expected.length && expected.every((p) => actual.includes(p.id)), message);
}
// Entry from a fresh tab matters here. The first render precedes news initialization.
check(query(".report.active")[0]?.href.startsWith("#literature/GT/"), "review cold start");
check(query(".report").length === reviewIds.size && reviewIds.size === 18, "review report count");
check(query(".litTopic").length === reviewGroups.length, "review reading order");
check(query(".report")[0].querySelector(".badge.lit-issue"), "D.22 visible in list");
check(query(".report")[0].querySelector(".placement").textContent.includes("(conditional)"), "conditional GT in list");
// The panel of a principle. The header is there at once, and the rest when the record has come.
const panel = () => $("#detail").all();
const words = () => panel().map((n) => n.textContent ?? "").join("");
const bodyOf = () => $("#detail").querySelector(".principleBody");
check($("#detail").querySelector("h2") === undefined && panel().find((n) => n.tag === "h2").textContent && bodyOf().attributes["aria-busy"] === "true" && !bodyOf().children.length,
  "the header before the record");
const { classText, load: loadRecord, ready } = await module("app/record.js");
for (const p of principles) await loadRecord(p);
await new Promise((done) => setTimeout(done, 50));
check(!bodyOf().attributes["aria-busy"] && bodyOf().querySelector(".definitionPart"), "the record arrives");
check(panel().some((e) => e.href === references.treeLower[1]), "a source of GT");
const atlasIds = new Set([...reviewIds, ...projectVariants]);
const reviewPins = principles.filter((p) => atlasIds.has(p.id) && p.ranges.length);
check(reviewPins.length === 11, "nine literature placements and two project variants");
for (const id of ["GT", "DS"]) {
  const r = principles.find((p) => p.id === id).ranges[0];
  check(r.conditional && r.checked === (id === "DS" ? "upper" : undefined) && !r.exact && r.top === "usub" && r.bottom === "tsub", id + " conditional");
}
for (const [id, target] of [["FR","srp"], ["K4","srp"], ["SR","srp"], ["IX","mahScheme"]]) {
  const p = literature.find((p) => p.id === id);
  check(p.status === "announced" && p.ranges[0].top === target && p.ranges[0].exact, id + " announcement");
}
check(literature.filter((p) => p.status === "issue").every((p) => !p.ranges.length), "no issue pins");
check(!literature.some((p) => projectVariants.includes(p.id)), "local variants stay in project");
$("#detail").all().find((b) => b.textContent?.startsWith("Show on map")).onclick();
events.hashchange();
checkHeads(reviewPins, "review map membership");
check(query(".head.hasIssue.active").length, "GT on review map");
check(query(".groupHead").map((h) => h.dataset.members).join("|") === "FR K4 SR|TD KS", "only review members");
check(query(".pin.conditional").length === 2, "two conditional lower pins");
$("#detail").all().find((b) => b.matches(".relativeName") && b.textContent === principles.find((p) => p.id === "DS").name).onclick();
events.hashchange();
check(query(".head.active")[0].children[1].textContent === "DS", "GT to DS");
$("#literature").onclick();
events.hashchange();
check(query(".report").length === reviewIds.size, "return to expanded review");
load("#map/F/bounds/down/plg/-/dra/all");
checkHeads(principles.filter((p) => p.ranges.length), "default view");
check(query(".lane").length === 17, "compact default map");
function load(hash) {
  location.hash = hash;
  events.hashchange();
}
const pins = () => query(".pin").map((n) => parseFloat(n.style.top));
const first = pins();
const foldedCount = query(".row").length;
$("#fold").onclick();
events.hashchange();
check(query(".row").length === rows.length, "Unfold");
$("#fold").onclick();
events.hashchange();
check(query(".row").length === foldedCount, "Fold");
query(".foldone")[0].onclick();
events.hashchange();
check(query(".row").length > foldedCount, "Fold single family");
query(".foldone")[0].onclick();
events.hashchange();
query(".edge")[0].onclick();
check($("#dialog").open, "Edge detail");
$("#close").onclick();
$("#mapKey").querySelector(".edgeKey.direct").onclick();
events.hashchange();
check(!query(".edge.direct").length, "Arrow filter");
$("#mapKey").querySelector(".edgeKey.direct").onclick();
events.hashchange();
check(query(".edge.direct").length, "Restore direct edges");
$("#flip").onclick();
events.hashchange();
check(pins().every((x, i) => Math.abs(x + first[i] - 100) < 1e-7), "inversion");
for (const k of ["p", "g", "l", "pl", "pg", "lg", "plg"]) {
  load("#map/F/bounds/down/" + k);
  check(
    query(".interval").reduce((n, box) => n + headIds(box.querySelector(".head")).length *
        box.all().filter((x) => x.matches(".track")).length, 0) ===
      principles.flatMap((p) => p.ranges).filter((r) => k.includes(r.kind[0])).length,
    k,
  );
}
for (const id of entries) {
  for (const tab of ["statement", "bounds", "history"]) {
    load("#map/" + id + "/" + tab + "/down/plg");
    check(principles.some((p) => p.id === id) ? bodyOf().children.length >= 2 : $("#detail").children.length >= 2, id);
  }
}
// The address of a principle in small letters, except where a landmark has those letters as its own id.
for (const p of principles) {
  for (const text of [p.id, p.id.toLowerCase(), p.id.replace("+", "%2B")]) {
    load("#map/" + text);
    const landmark = rows.find((r) => r.id === text);
    check(document.title.startsWith((landmark ?? p).name + " · "), "#map/" + text + " shows " + document.title);
  }
}
// A press on the strip or its button leads to the panel, or to the definition where that lies low. Selecting text does not.
{
  load("#map/FC");
  const strip = $("#strip"), panel = $("#detail"), body = panel.querySelector(".principleBody"), went = [];
  const kept = Object.getOwnPropertyDescriptor(globalThis, "innerHeight");
  const press = (onButton, selected, high, top) => {
    went.length = 0;
    Object.defineProperty(globalThis, "innerHeight", { value: high, configurable: true, writable: true });
    globalThis.getSelection = () => ({ isCollapsed: !selected, anchorNode: strip });
    body.getBoundingClientRect = () => ({ top });
    strip.onclick({ target: { closest: () => onButton ? {} : null } });
    return went.join();
  };
  strip.contains = (e) => e === strip;
  panel.scrollIntoView = () => went.push("panel");
  body.scrollIntoView = () => went.push("definition");
  panel.focus = () => went.push("focus");
  check(press(false, false, 780, 200) === "panel,focus" && press(true, true, 780, 200) === "panel,focus", "a press on the strip");
  check(press(false, false, 360, 200) === "definition,focus", "a press on the strip on a low screen");
  check(press(false, true, 780, 200) === "", "selecting the text of the strip moves the page");
  for (const e of [panel, body]) for (const name of ["scrollIntoView", "focus", "getBoundingClientRect"]) delete e[name];
  delete globalThis.getSelection;
  if (kept) Object.defineProperty(globalThis, "innerHeight", kept);
  else delete globalThis.innerHeight;
}
load("#map/F/bounds/down/plg");
$("#literature").onclick();
events.hashchange();
check(query(".report.active")[0].href.startsWith("#literature/LT/"), "open literature from project");
const issue = query(".report.lit-issue").find((r) => r.href.startsWith("#literature/HB/"));
check(issue, "flagged shift closure");
issue.onclick();
events.hashchange();
check(
  $("#detail").all().some((n) => n.matches(".problem"))  && words().includes("has a known problem"),
  "reason for withholding calibration",
);
load("#literature/ST/bounds/down/plg/-/dra/all/conjecture");
check(query(".report.active")[0].href.startsWith("#literature/ST/"), "deep-link conjecture");
check(query(".report").every((r) => r.querySelector(".badge.lit-conjecture")), "conjecture filter");
check(!query(".report").some((r) => r.href.startsWith("#literature/LT/")), "LT status is specific to Hu");
load("#literature/LT/bounds");
const toMap = $("#detail").all().find((b) => b.textContent?.startsWith("Show on map"));
toMap.onclick();
events.hashchange();
check(query(".head.active")[0].children[1].textContent === "LT", "literature to strength");
const placed = literature.filter((p) => p.ranges.length);
check(literature.filter((p) => p.id === "LT").length === 1, "LT benchmark");
for (const [key, [label, url]] of Object.entries(literatureReferences)) {
  check(!sources[key] && label && new URL(url).protocol === "https:", key);
}
for (const p of literature) {
  check(statusLabels[p.status] && p.by && p.topic && references[p.source], p.id);
  if (p.extra) {
    check(
      statusLabels[p.extra.status] && p.extra.refs.every((k) => references[k]),
      "secondary status " + p.id,
    );
  }
  check(
    p.ranges.every((r) => r.kind === "paper" && !r.checked && (!r.exact || (r.tag && r.top === r.bottom))),
    p.id,
  );
  load("#literature/" + p.id + "/statement");
  check(
    query(".report.active").length === 1 && query(".report").length === literature.length,
    "reading " + p.id,
  );
  check($("#detail").all().some((x) => x.href === references[p.source][1]), "link " + p.id);
  if (!p.ranges.length) {
    load("#map/" + p.id + "/bounds");
    check(query(".report.active").length === 1 && !query(".head").length, "no invented pin " + p.id);
  }
}
for (const k of Object.keys(statusLabels)) {
  const b = $("#layers").querySelector(".litFilter.lit-" + k);
  b.onclick();
  events.hashchange();
  check(
    query(".report").length === literature.filter((p) => p.status === k || p.extra?.status === k).length,
    k,
  );
  check(query(".report.active").length === 1, "selected " + k);
}
check($("#mapKey").hidden && $("#keyToggle").hidden, "map key hidden in literature index");
for (const direction of ["up", "down"]) {
  load("#map/FB/bounds/" + direction + "/plg/-/dra/all");
  const key = $("#mapKey");
  check(key.hidden && !$("#keyToggle").hidden && key.querySelector(".literatureTag"), "the key is closed, and explains LIT");
  check(key.querySelector(".questionMark") && query(".head.hasConjecture").length > 0, "conjecture key");
  checkHeads(principles.filter((p) => p.ranges.length), "all entries after grouping");
  check(query(".literatureTag").length === placed.length - 17, "one book per visible literature box");
  const expectedGroups = ["FR K4 SR IC IM KG UK", "FE AP BR IX", "PH KM GS HY EW",
    "ET FP 3Q", "FC PF", "FB FD WS", "TD LS KS"];
  check(query(".groupHead").length === expectedGroups.length, "all matching tracks grouped");
  for (const head of query(".head")) {
    if (head.dataset.members) {
      check(expectedGroups.includes(head.dataset.members), "group membership");
      const external = literature.some((p) => p.id === headIds(head)[0]);
      check(!!head.querySelector(".literatureTag") === external && head.attributes["aria-haspopup"] === "dialog", "group source");
      check(head.querySelector(".groupCount").textContent === "×" + headIds(head).length, "visible count");
      check(headIds(head).every((id) => head.dataset.hint.includes(id + " · ")), "hover names");
      check(head.classList.contains("hasConjecture") === headIds(head).some((id) => ["UK","FB","FD"].includes(id)), "group conjecture");
      head.onclick();
      const list = $("#content").children;
      check($("#dialog").open && list.length === headIds(head).length, "open grouped list");
      for (const [i, id] of headIds(head).entries()) {
        const p = principles.find((p) => p.id === id);
        const row = list[i];
        check(row.href.startsWith("#map/" + id + "/-/" + direction), id + " target");
        check(row.all().some((el) => el.textContent === p.ranges[0].label), id + " individual base");
        check(row.querySelector(p.status ? ".badge.lit-" + p.status : ".paper"), id + " status");
        if (id === "UK") check(row.querySelector(".badge.lit-conjecture"), "UK secondary status");
      }
      $("#close").onclick();
      continue;
    }
    const p = principles.find((p) => p.id === head.children[1].textContent);
    const external = literature.includes(p);
    check(!!head.querySelector(".literatureTag") === external, "book tag on " + p.id);
    // The text over a name: code, name, and for the literature the status and the author.
    const form = classText(p.id);
    check(head.dataset.hint === p.id + " · " + p.name + (form && " · " + form) + (external ? "\n" + statusLabels[p.status] + " · " + p.by : "") +
      ({ issue: "\nAlso: issue in text", conjecture: "\nAlso: conjecture" }[p.extra?.status] ?? ""), "text over " + p.id);
    if (external) {
      check(key.querySelector(".badge.lit-" + p.status), "frame for " + p.status);
      check(
        head.classList.contains("hasConjecture") === (p.extra?.status === "conjecture"),
        "question mark on " + p.id,
      );
    }
  }
  check($("#detail").querySelector(".fromLine").querySelector(".literatureTag"), "book on details");
  const interval = (id) => query(".interval").find((box) => headIds(box.querySelector(".head")).includes(id));
  const mixed = interval("IM");
  for (const id of ["FB", "EC", "ET"]) {
    const box = interval(id);
    check(box.querySelector(".stem") && box.querySelector(".consequence").textContent === "Con", id + " range");
    check(!box.querySelector(".pin.exact") && !!box.querySelector(".pin.conditional") === (id === "ET"), id + " pin shape");
    check(!!box.classList.contains("tagAbove") === (direction === "up"), id + " clearance");
  }
  check(interval("TD").querySelector(".pin.solo") && !interval("TD").querySelector(".stem"), "upper only");
  check(interval("GT") !== interval("FB") && interval("GT").querySelector(".pin.conditional"), "conditional GT");
  check(interval("EC") !== interval("FB") && interval("DS") !== interval("EC"), "source and conditional differences");
  check(interval("RW") !== interval("ET") && interval("RW").querySelector(".track.lean"), "Lean separates RW");
  check(mixed.querySelector(".pin.exact") && mixed.querySelector(".track.paper"), "single exact pin");
  mixed.querySelector(".track").onclick();
  const choice = $("#content").children.find((a) => a.href.startsWith("#map/IM/"));
  choice.onclick({ metaKey: true });
  check($("#dialog").open && location.hash.startsWith("#map/FB/"), "open in another tab");
  choice.onclick();
  events.hashchange();
  check(!$("#dialog").open && query(".groupHead.active")[0].children[0].textContent === "IM", "select from pin");
  const members = () => $("#detail").all().filter((n) => n.matches(".memberId"));
  check(members().map((a) => a.textContent).join(" ") === "FR K4 SR IC IM KG UK" && members().find((a) => a.attributes["aria-current"]).textContent === "IM", "the row above the name");
  members().find((a) => a.textContent === "UK").onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/UK/-/" + direction) && query(".lane").length === 17, "switch member in place");
  interval("ET").querySelector(".track").onclick();
  $("#content").children[2].onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/3Q/-/") && members().length === 5, "project bar opens picker");
  load("#map/RW/bounds/" + direction + "/p/-/dra/all");
  // Codex (GPT-6), 2027-01-01. The new RW paper proof leaves the transfers to ET and FP as drafts.
  check(interval("RW") !== interval("ET") && members().length === 5 &&
    interval("RW").all().filter((n) => n.matches(".pin.checked")).length === 2 &&
    interval("ET").querySelector(".pin.conditional"), "paper-only RW has two checked ends and ET remains conditional");
  // F has a checked upper end. The bounds of PF and FC are drafts at both ends.
  check(interval("PF") === interval("FC") && interval("PF") !== interval("F"), "a tick distinguishes otherwise matching pins");
  check(query(".pin.checked").length && !interval("PF").querySelector(".pin.checked") && interval("F").all().filter((n) => n.matches(".pin.checked")).length === 1, "the ticks of F and PF");
  $("#layers").querySelector(".lean").onclick();
  events.hashchange();
  check(interval("RW") !== interval("ET") && interval("RW").querySelector(".head.active"), "RW remains selected with Lean shown");
  load("#map/PH/statement/" + direction + "/plg/-/dra/literature");
  check(query(".groupHead.active")[0].dataset.members === expectedGroups[2], "1-consistency group deep link");
  check(members().length === 5 && !members().some((a) => a.textContent === "A1"), "PH has the four of its strength beside it");
  members()[1].onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/KM/-/") && members().length === 6, "a new link names no part of the panel");
  load("#map/IX/bounds/" + direction + "/plg/-/dra/review");
  check(!query(".groupHead.active").length, "single visible Mahlo member");
}
load("#map/F/bounds/down/lg/-/dra/all");
check(!query(".literatureTag").length, "paper turned off");
load("#map/FB/bounds/down/plg/-/dra/literature");
checkHeads(placed, "literature filter");
check($("#detail").querySelector(".badge.lit-published"), "the status of FB");
check(
  query(".head.lit-claim").length && query(".head.lit-published").length &&
    query(".head.lit-announced").length,
  "literature frames",
);
const scope = $("#layers").querySelector(".scope");
scope.value = "project";
scope.onchange();
events.hashchange();
checkHeads(principles.filter((p) => !p.status), "project filter");
check(!query(".literatureTag").length, "project only");
check(!$("#detail").querySelector(".fromLine"), "no line about the source for an entry of the project");
// The key explains every mark that the map uses exactly once, with every filter, and the six statuses.
for (const scope of ["all", "project", "literature", "review"]) {
  for (const kinds of ["plg", "p", "l", "g"]) {
    for (const way of ["down", "up"]) {
      load("#map/" + { literature: "FB", review: "GT" }[scope] + "/bounds/" + way + "/" + kinds + "/-/dra/" + scope);
      const key = $("#mapKey").all(), where = [scope, kinds, way].join(" ");
      const samples = (cls) => key.filter((n) => n.matches(cls)).length;
      const once = (mark, sample = mark, n = samples(sample)) => check(!query(mark).length || n === 1, `key: ${mark} explained ${n} times in ${where}`);
      once(".literatureTag");
      once(".groupCount", ".countSample");
      for (const type of ["exact", "conditional", "checked", "solo"]) once(".pin." + type);
      once(".stem");
      for (const status of ["published", "claim", "announced", "mixed"]) once(".head.lit-" + status, status === "mixed" ? ".mixedSample" : ".badge.lit-" + status);
      once(".head.hasIssue", ".issueMark");
      once(".head.hasConjecture", ".questionMark");
      once(".side", ".hatchSample");
      once(".classTag", ".classSample");
      once(".foldone", ".foldSample");
      once(".marks", ".samplePin.mini");
      for (const kind of Object.keys(kinds)) once(".edge." + kind, ".edgeKey." + kind);
      for (const tag of query(".consequence")) check(key.filter((n) => n.matches(".tagSample") && n.textContent === tag.textContent).length === 1, "key: " + tag.textContent + " in " + where);
      const colors = key.find((n) => n.matches(".keyColors")).all();
      for (const kind of ["paper", "lean", "goal"]) check(colors.filter((n) => n.matches(".samplePin." + kind)).length === 1, "key: " + kind);
      for (const status of Object.keys(statusLabels)) check(samples(".badge.lit-" + status) === 1, "key: " + status);
      const ends = key.find((n) => n.matches(".barEnds"));
      check(ends.children[way === "up" ? 1 : 0].textContent === "this assumption proves it", "key: direction " + where);
      check(!$("#legend").children.length, "nothing below the map");
    }
  }
}
// A glyph shows what the data say and no more. The key has a line for everything that a glyph in use can show.
{
  const drawn = (f) => JSON.stringify(glyph(f, 20).all().map((n) => n.attributes)), parts = glyphKey(principles.some((p) => p.features.beautiful));
  const values = (of) => parts.filter((part) => part.of === of).flatMap((part) => part.lines.map((line) => line.value));
  for (const { of, lines } of parts) check(values(of).length === lines.length && new Set(values(of)).size === lines.length, "each line of the glyph key once: " + of);
  load("#map/F");
  const key = $("#mapKey").all().filter((n) => n.matches(".keyGlyphs"));
  check(key.length === 1 && key[0].all().filter((n) => n.matches(".glyphSample")).length === parts.flatMap((part) => part.lines).length, "glyphs in the key");
  const onBar = (scale) => !scale ? "none" : scale.bottom === null ? "cap" : scale.bottom === scale.top ? "point" : "bar";
  for (const p of principles) {
    const record = recordIndex[p.id], f = p.features, has = (...words) => words.some((word) => record.support.includes(word));
    check(record?.nature, p.id + " has a record for its glyph");
    check(f.origin === (p.status ? "literature" : "ours"), p.id + " glyph: origin");
    check((f.kind === "fragment") === (record.nature === "model-fragment construction"), p.id + " glyph: kind");
    check(f.support === (has("Lean-checked") ? "lean" : has("checked by a second reader", "published") ? "checked" : record.support.length ? "draft" : "open"), p.id + " glyph: support");
    check(f.form === (record.class ?? null), p.id + " glyph: form");
    check(f.beautiful === !!record.beautiful, p.id + " glyph: a spark only from the record");
    const bar = p.ranges.find((r) => r.kind !== "goal");
    check(!f.scale === !bar && (!bar || (f.scale.bottom === null) === !bar.bottom && f.scale.top >= 0 && f.scale.top <= (f.scale.bottom ?? 1) && (f.scale.bottom ?? 1) <= 1), p.id + " glyph: scale");
    for (const [of, value] of [["source", f.source], ["support", f.support], ["scale", onBar(f.scale)], ["origin", f.origin]]) check(values(of).includes(value), p.id + " glyph is in the key: " + of);
    check(values("form").some((form) => outlineOf(form) === outlineOf(f.form)), p.id + " glyph is in the key: outline");
  }
  for (const [id, source] of Object.entries({ RW: "woodin", F: "huge", DD: "rank", UNF: "vopenka", "LP+": "measurable", DS: "subtle", ZM: "mahlo", ETW: "arithmetic" })) {
    check(ids(id).features.source === source, id + " was drawn from " + ids(id).features.source);
  }
  function ids(id) { return principles.find((p) => p.id === id); }
  // Without the colours every value of every mark still makes another drawing.
  const plain = (f) => JSON.stringify(glyph(f).all().map(({ attributes: a }) => [a.d, a.transform, a["stroke-width"], a.fill === "none", a.fill === "#0d1014"]));
  const base = { kind: "statement", origin: "ours", support: "open", source: "huge", form: "Pi^0_2", scale: null, beautiful: false };
  const differs = (name, list) => check(new Set(list.map((value) => plain({ ...base, [name]: value }))).size === list.length, "told apart without color: " + name);
  differs("kind", ["statement", "fragment"]);
  differs("origin", ["ours", "literature"]);
  differs("support", ["lean", "checked", "draft", "open"]);
  differs("source", values("source"));
  differs("form", ["Pi^0_1", "Pi^0_2", "Pi^0_3", "Pi^0_4", "Sigma^1_1", null]);
  differs("scale", [null, { top: .5, bottom: null }, { top: .5, bottom: .5 }, { top: .2, bottom: .5 }]);
  differs("beautiful", [false, true]);
  check(outlineOf("Pi^1_1") === "diamond" && outlineOf("Sigma^0_1") === "diamond" && outlineOf("Pi^0_7") === "octagon", "outlines of other classes");
  const own = principles.filter((p) => !p.status), different = (list) => new Set(list.map((p) => drawn(p.features))).size;
  check(different(principles) >= 40 && different(own) >= 16, `glyphs that differ: ${different(principles)}, ${different(own)} of them in the project`);
  check(features({}).support === "open" && !features({}, { beautiful: { by: "x" } }).beautiful, "a glyph without a record shows the least");
  check(features({}, { beautiful: { reason: "x", by: "x" } }).beautiful, "a recorded judgement lights the spark");
  glyph(features({})); // an entry with nothing recorded can be drawn
}
// The filter by the class of the statement. Each view has one button for each class among its entries.
{
  const buttons = () => $("#layers").all().filter((b) => b.matches(".classButton")), bring = () => $("#layers").all().find((b) => b.matches(".allClasses") && String(b.attributes["aria-disabled"]) === "false");
  const press = (b, event) => { b.onclick(event); events.hashchange(); };
  const classOf = (p) => recordIndex[p.id].class ?? "none", onMap = principles.filter((p) => p.ranges.length);
  const offered = (list) => ["Pi^0_1", "Pi^0_2", "Pi^0_3", "Pi^0_4", "Sigma^1_1", "none"].filter((form) => list.some((p) => classOf(p) === form));
  const on = () => buttons().filter((b) => b.attributes["aria-pressed"] === true || b.attributes["aria-pressed"] === "true").length;
  const but = (...forms) => onMap.filter((p) => !forms.includes(classOf(p)));
  storage.delete("cardinals:hiddenClasses");
  load("#map/F/-/down/plg/-/dra/all/all");
  check(new Set(principles.map(classOf)).size === offered(principles).length, "the order of the classes has every class of the data");
  check(buttons().length === offered(onMap).length && on() === buttons().length && !bring(), "one button for each class, and all on");
  check(location.hash.split("/").length === 9, "an older address, without the classes");
  checkHeads(onMap, "all classes");
  press(buttons()[0]);
  check(location.hash.endsWith("/p01") && storage.get("cardinals:hiddenClasses") === "p01" && on() === buttons().length - 1 && bring(), "the first class off");
  checkHeads(but("Pi^0_1"), "without the first class");
  check(location.hash.startsWith("#map/F/"), "an entry that is still shown stays selected");
  press(buttons()[1]);
  checkHeads(but("Pi^0_1", "Pi^0_2"), "two classes off");
  check(!location.hash.startsWith("#map/F/") && query(".head.active").length === 1, "another entry is selected when the filter hides the selected one");
  load("#map/F");
  check(query(".head.active").length === 1, "the address of an entry shows its class");
  checkHeads(but("Pi^0_1"), "the address of an entry keeps the other classes as they were");
  press(buttons()[2], { shiftKey: true });
  checkHeads(onMap.filter((p) => classOf(p) === "Pi^0_3"), "one class alone");
  press(buttons()[2]);
  checkHeads(onMap, "the last class off brings all back");
  press(buttons()[0]);
  press(bring());
  checkHeads(onMap, "all back");
  check(location.hash.endsWith("/-") && !bring(), "no class is hidden in the address");
  load("#map/F/-/down/plg/-/dra/all/all/p01,p02,p03,p04,s11,none");
  checkHeads(onMap.filter((p) => classOf(p) === "Pi^0_2"), "an address that hides every class shows that of its entry");
  // With the other filters. Nothing may be left, and then a cardinal is selected and the map says so.
  load("#map/F/-/down/l/-/dra/all/all/-");
  press(buttons()[0], { shiftKey: true });
  check(!query(".head").length && query(".nothingLeft").length === 1 && query(".row.active").length === 1, "nothing passes the filters");
  press(bring());
  check(query(".head").length && !query(".nothingLeft").length, "and back");
  // The search is not filtered, and what is chosen there is shown.
  load("#map/w/-/down/plg/-/dra/all/all/p02");
  $("#find").onclick();
  const found = $("#content").all().filter((b) => b.matches(".jump"));
  check(found.length === principles.length + rows.length && found.filter((b) => b.children[0].tag === "svg").length === principles.length, "the search has every entry, principles with their glyph");
  found[principles.findIndex((p) => p.id === "RW")].onclick();
  events.hashchange();
  check(query(".head.active").length === 1 && location.hash.startsWith("#map/RW/"), "an entry from the search is shown");
  for (const [scope, id] of [["project", "F"], ["literature", "FB"], ["review", "GT"]]) {
    load("#map/" + id + "/-/down/plg/-/dra/" + scope + "/all/-");
    const inside = onMap.filter((p) => scope === "project" ? !p.status : scope === "literature" ? p.status : atlasIds.has(p.id));
    check(buttons().length === offered(inside).length, "the classes of " + scope);
  }
  load("#list/F/-/down/plg/-/dra/all/all/p02");
  check(buttons().length === offered(principles.filter((p) => !p.status)).length && on() === buttons().length, "the list shows its entry");
  press(buttons()[0]);
  check(query(".listed").length === 3 && query(".listed.active").length === 1, "the list without its largest class");
  press(bring());
  check(query(".listed").length === 24, "the whole list");
  storage.delete("cardinals:hiddenClasses");
}
// The key opens on a press, and Escape or another view closes it.
$("#keyToggle").onclick();
check(!$("#mapKey").hidden && $("#keyToggle").attributes["aria-expanded"] === "true", "open the key");
escape();
check($("#mapKey").hidden && $("#keyToggle").attributes["aria-expanded"] === "false", "Escape closes the key");
$("#keyToggle").onclick();
load("#list/F");
load("#map/F");
check($("#mapKey").hidden && ![...storage.keys()].some((k) => /:(key|intro|news)$/.test(k)), "the key is closed in another view, and not remembered");
// The list has each entry of the project once, in the order of the map's rows, with the ranges that the map shows.
const own = principles.filter((p) => !p.status);
check(own.length === 24, "24 project entries");
const listed = () => query(".listed").map((a) => a.dataset.entry);
for (const way of ["down", "up"]) {
  for (const kinds of ["p", "l", "g", "pl", "pg", "lg", "plg"]) {
    const where = "list " + way + " " + kinds;
    load("#list/F/bounds/" + way + "/" + kinds + "/-/dra/project");
    const shown = (p) => p.ranges.filter((r) => kinds.includes(r.kind[0]));
    const expected = own.filter((p) => shown(p).length), found = listed();
    check(found.length === expected.length && expected.every((p) => found.includes(p.id)), where + ": each entry once");
    const onMap = arrange({ scope: "project", open: [], reverse: false, enabled: ["paper", "lean", "goal"].filter((k) => kinds.includes(k[0])) });
    check(onMap.lanes.flat().flatMap((box) => box.members).every((p) => found.includes(p.id)), where + ": the entries of the map");
    const tops = found.map((id) => index.indexOf(shown(principles.find((p) => p.id === id))[0].top));
    check(tops.every((x, i) => !i || (way === "down" ? tops[i - 1] <= x : tops[i - 1] >= x)), where + ": order");
    for (const a of query(".listed")) {
      const p = principles.find((p) => p.id === a.dataset.entry);
      const words = a.all().map((n) => n.textContent ?? "").join("\n");
      check(a.all().filter((n) => n.matches(".listRange")).length === shown(p).length, where + ": ranges of " + p.id);
      for (const r of shown(p).filter((r) => r.kind !== "goal")) {
        for (const end of [r.top, r.bottom]) check(!end || words.includes(rows.find((x) => x.id === end).name), where + ": " + p.id + " " + end);
        check(!r.conditional || words.includes("(conditional)"), where + ": conditional " + p.id);
      }
      // A bound on paper says "draft" exactly where a main bound of the record at that end is one.
      shown(p).forEach((r, i) => {
        if (r.kind === "goal") return;
        const line = a.all().filter((n) => n.matches(".listRange"))[i];
        for (const [side, at] of [["upper", r.top], ["lower", r.bottom]]) {
          const said = line.all().find((n) => n.matches(side === "upper" ? ".listUpper" : ".listLower")).all().some((n) => n.matches(".listDraft"));
          const draft = ready(p).bounds.some((b) => b.main && b.checked === "draft" && b.at === at && [side, "exact"].includes(b.side));
          check(said === (r.kind === "paper" && !!at && draft), where + ": the mark of a draft, " + p.id + " " + side);
        }
      });
    }
  }
}
load("#list/F/bounds/down/plg/-/dra/literature");
check(listed().length === 24 && query(".listed.active")[0].dataset.entry === "F", "the list has the project's entries only");
check(query(".listTwin").length === 6, "entries with the same range as the one above");
const listOrder = $("#layers").children.find((e) => e.attributes["aria-label"] === "Order of the list");
listOrder.value = "name";
listOrder.onchange();
check(listed()[0] === "P" && $("#flip").hidden, "list by name");
listOrder.value = "lower";
listOrder.onchange();
check(principles.find((p) => p.id === listed()[0]).ranges[0].bottom === "ah", "list by lower bound");
listOrder.value = "upper";
listOrder.onchange();
query(".listed").find((a) => a.dataset.entry === "RW").onclick();
check(location.hash.startsWith("#list/RW/"), "a press in the list stays in the list");
load("#origins/F/history");
check(query(".tree").length === origins.length, "history");
load("#implications/e/from/down/plg/-/dra");
check(query(".proofLink").length === conclusions.get("e").length, "outgoing paths");
const proofSearch = $("#layers").querySelector(".proofSearch");
proofSearch.value = "woodin";
proofSearch.oninput();
check(
  query(".proofLink").length > 0 &&
    query(".proofLink").every((b) => b.children[0].textContent.toLowerCase().includes("woodin")),
  "filter names",
);
check(query(".proofLink")[0].children[0].textContent === "Woodin", "filter puts the exact name first");
proofSearch.value = "";
proofSearch.oninput();
query(".proofLink").find((b) => b.children[0].textContent === "Superstrong").onclick();
check($("#content").querySelector(".proofStep"), "proof dialog");
$("#close").onclick();
load("#implications/w/to/down/plg/-/a");
check(
  query(".proofLink").length === relations.filter((e) => e.to === "w" && e.kind === "ambient").length,
  "incoming paths",
);
load("#implications/v/catalogue");
for (const e of premises) {
  check(
    e.refs.length && e.refs.every((k) => sources[k] || references[k]),
    e.from + " references " + e.refs,
  );
}
const has = (a, b, m) => conclusions.get(a).some((e) => e.to === b && e.mode === m);
for (
  const [a, b, m] of [
    ["tp", "srp", "exists"],
    ["tsub", "srp", "exists"],
    ["srp", "nine", "exists"],
    ["mahScheme", "ma", "exists"],
    ["base", "atr", "exists"],
    ["aca", "is1", "exists"],
    ["e", "ss", "ambient"],
    ["e", "w", "ambient"],
    ["e", "tp", "exists"],
    ["e", "ine", "ambient"],
    ["ce", "pcs", "exists"],
    ["e", "s", "same"],
    ["e", "s", "limit"],
    ["tp", "nine", "ambient"],
    ["pcw", "mkp", "ambient"],
    ["w", "strong", "rank"],
    ["w", "mkp", "limit"],
    ["ram", "ine", "limit"],
    ["sub", "wc", "limit"],
    ["sub", "uplift", "rank"],
    ["s", "ss", "limit"],
    ["m", "nine", "same"],
    ["pcw", "tp", "exists"],
    ["ss", "w", "same"],
    ["pcine", "diag", "exists"],
    ["strong", "mkp", "same"],
  ]
) check(has(a, b, m), "missing " + a + " " + m + " " + b);
for (
  const [a, b, m] of [
    ["w", "strong", "exists"],
    ["w", "m", "same"],
    ["e", "s", "ambient"],
    ["s", "ss", "same"],
    ["ram", "ine", "same"],
    ["sub", "wc", "same"],
    ["v", "e", "limit"],
    ["v", "e", "exists"],
    ["w", "m", "ambient"],
    ["pcw", "strong", "ambient"],
    ["wn", "w", "ambient"],
    ["nm", "m", "ambient"],
  ]
) check(!has(a, b, m), "unsupported " + a + " " + m + " " + b);
const keys = new Set();
for (const e of relations) {
  const key = [e.from, e.to, e.mode].join("/");
  check(!keys.has(key) && e.from !== e.to, key);
  keys.add(key);
  check(e.path[0].from === e.from && e.path.at(-1).to === e.to && e.path.at(-1).result === e.mode, key);
  for (const [i, step] of e.path.entries()) {
    if (!i) continue;
    const prev = e.path[i - 1];
    check(step.from === prev.to, key);
    if (step.mode === "rename") check(prev.result === "ambient", key);
    if (prev.result === "rank") check(step.result === "rank" || step.absolute, key);
  }
}
for (const id of ["s", "w", "v", "ram", "ine", "m", "ww", "wn", "nm", "sub", "wc", "h", "ah"]) {
  check(!conclusions.get(id).some((e) => e.mode === "ambient"), "leaked rank for " + id);
}
let composed = 0;
for (const left of relations) {
  for (const right of conclusions.get(left.to)) {
    const scope = compose[left.mode][right.mode];
    if (!scope) continue;
    const supported = (m) => keys.has([left.from, right.to, m].join("/"));
    const ok = supported(scope) || (scope === "exists" && ["same", "ambient", "limit"].some(supported)) ||
      (scope === "rank" && supported("limit"));
    check(ok, [left.from, left.mode, left.to, right.mode, right.to, scope].join(" "));
    composed++;
  }
}
console.error({
  premises: premises.length,
  composed,
  distinctPairs: new Set(relations.map((e) => e.from + "/" + e.to)).size,
});
check(query(".rel").length === rows.flatMap((x) => x.links).length, "links");
$("#help").onclick();
$("#find").onclick();
let tests = 0;
const edgeKinds = Object.keys(kinds);
for (
  const open of [
    [],
    groups,
    ...groups.map((g) => [g]),
    ...groups.map((g) => groups.filter((k) => k !== g)),
  ]
) {
  for (const flags of ["p", "g", "l", "pl", "pg", "lg", "plg"]) {
    const enabled = ["paper", "lean", "goal"].filter((k) => flags.includes(k[0]));
    const down = arrange({ open, enabled, reverse: false });
    const up = arrange({ open, enabled, reverse: true });
    for (const layout of [up, down]) {
      const { shown, lanes, pos } = layout;
      let width = 0;
      for (const lane of lanes) {
        for (const item of lane) {
          check(width <= item.width, "incorrect paper ordering");
          width = item.width;
          for (const range of item.ranges) {
            for (const id of [range.top, range.bottom].filter(Boolean)) {
              check(shown[pos(id)].id === id, "missing pin");
              check(pos(id) >= item.first && pos(id) <= item.last, "pin out of range");
            }
          }
          for (const other of lane) {
            if (item !== other) {
              const gap = item.p.status || other.p.status ? 2 : 1;
              check(item.last + gap < other.first || item.first > other.last + gap, "heading clearance");
            }
          }
        }
      }
      const edges = visibleEdges(shown, edgeKinds);
      check(
        edges.some((e) => e.from === "e" && e.to === "ss" && e.kind === "ambient"),
        "extendible ambient arrow",
      );
      check(edges.filter((e) => e.archived).length === 12, "Lost archive comparisons");
      for (const e of edges) check(shown[e.a].id === e.from && shown[e.b].id === e.to, "reversed edge");
      tests++;
    }
    for (const [l, lane] of down.lanes.entries()) {
      for (const [n, item] of lane.entries()) {
        const inverse = up.lanes[l][n];
        check(
          item.p.id === inverse.p.id && item.first + inverse.last === up.shown.length - 1,
          "interval inversion",
        );
      }
    }
  }
}
for (const scope of ["project", "literature", "review"]) {
  for (const open of [[], groups]) {
    for (const reverse of [false, true]) {
      const { lanes } = arrange({ scope, open, reverse, enabled: ["paper", "lean", "goal"] });
      const expected = scope === "review" ? reviewPins : scope === "literature" ? placed : principles.filter((p) => !p.status);
      const displayed = lanes.flat().flatMap(({ members }) => members);
      check(
        displayed.length === expected.length && expected.every((p) => displayed.includes(p)),
        scope + " membership",
      );
      for (const lane of lanes) {
        for (const a of lane) {
          for (const b of lane) {
            if (a !== b) {
              const gap = a.p.status || b.p.status ? 2 : 1;
              check(a.last + gap < b.first || b.last + gap < a.first, scope + " heading overlap");
            }
          }
        }
      }
    }
  }
}
// Names come before entries that only mention the word. Those say where.
const { search } = await module("app/dialogs.js");
for (
  const [query, id] of Object.entries({
    woodin: "w", f: "F", rw: "RW", huge: "h", vopenka: "v", laver: "LT", "2-huge": "h2", "paris harrington": "PH",
    jonsson: "jonsson", atr0: "atr", wc: "wc",
  })
) {
  const hits = search(query);
  check(hits[0]?.item.id === id, "search " + query + " starts with " + hits[0]?.item.id);
  const firstReason = hits.findIndex((h) => h.reason);
  check(firstReason < 0 || hits.slice(firstReason).every((h) => h.reason), "search " + query + " mixes names and texts");
}
check(search("").length === principles.length + rows.length, "search without a query");
const reasons = new Set(["friedman", "h(3)", "srp", "vopenka", "level", "woodin"].flatMap((q) => search(q).map((h) => h.reason ?? "")));
check([...reasons].every((r) => ["", "in the author line", "in the defined terms", "short label", "short code"].includes(r)) && reasons.has("in the author line") &&
  reasons.has("short label"), "places where the search looks: " + [...reasons]);
// The one-sentence description of an entry stays in the data, and no script reads it. The news has a word of the same
// name, and so have the review lists of the records (record.js, principle.js).
for (const { name } of Deno.readDirSync(new URL("app/", local))) {
  const text = Deno.readTextFileSync(new URL("app/" + name, local));
  check(["news.js", "record.js", "principle.js"].includes(name) || !/\.summary\b/.test(text), "a description is read in " + name);
}
console.error({
  reports: literature.length,
  plotted: placed.length,
  unplaced: literature.length - placed.length,
});
console.error({ tests, rows: rows.length, edges: relations.length, groups: groups.length });
console.error(
  "Atlas data, selections, orientation, tabs, filters, guide and search rendered with stub DOM",
);

for (const [, kind, , , key, targets] of findings) {
  check(kind === "Literature" ? references[key]?.[1].startsWith("review/") : sources[key] || /^[a-f0-9]{40}$/.test(key), key);
  for (const id of targets || []) check(principles.some((p) => p.id === id), id);
}
for (const id of ["EC", "CS", "SH", "PV", "XM"]) {
  check(principles.find((p) => p.id === id).ranges[0].bottom === "tsub", id + " lower theory");
}
for (const id of ["ET", "FP"]) {
  const r = principles.find((p) => p.id === id).ranges[0];
  check(
    r.top === "ww" && r.bottom === "w" && r.conditional && r.kind === "paper",
    id + " inherited RW scope",
  );
}
check(has("usub", "tsub", "exists") && !has("tsub", "usub", "exists"), "scheme direction");
check(has("ds", "dp", "exists") && !has("dp", "ds", "exists"), "normality direction");
const newsItems = (cls) => $("#newsList").all().filter((n) => n.matches(cls));
check(newsItems(".finding").length === findings.length, "news");
check(slugs.length === findings.length && new Set(slugs).size === slugs.length &&
  slugs.every((s, i) => /^\d{4}-\d\d-\d\d(-[a-z0-9]+)+$/.test(s) && s.startsWith(findings[i][0])), "addresses of the news");
check(newsItems(".newsTitle").every((a, i) => a.href === "#news/" + slugs[i] && a.textContent === findings[i][2]), "each title links to its item");
$("#newsFilters").children.find((n) => n.textContent === "Literature").onclick();
check(newsItems(".finding.literature").length === 2, "literature news");
for (const b of newsItems(".pill").filter((n) => n.textContent.endsWith(" report ›"))) {
  b.onclick();
  events.hashchange();
  check(query(".report.active")[0].href.startsWith("#literature/" + b.textContent.split(" ")[0] + "/"), "review navigation");
}
$("#newsFilters").children[0].onclick();
for (const b of newsItems(".pill")) {
  if (!b.textContent.endsWith(" on map ›")) continue;
  const id = b.textContent.split(" ")[0];
  b.onclick();
  events.hashchange();
  check(headIds(query(".head.active")[0]).includes(id), "news navigation " + id);
}
for (const b of $("#newsFilters").children.slice(1, 4)) {
  b.onclick();
  const count = findings.filter((f) => f[1] === b.textContent).length;
  check(
    count > 0 && newsItems(".finding").length === count,
    b.textContent,
  );
}
check(!$("#newsFilters").children.some((n) => n.textContent === "Commits"), "no commit filter");
// Closed at first at every width, whatever the old key says. Opened by hand, the column is remembered.
const wide = (width) => {
  document.body.clientWidth = width;
  resized.forEach((fn) => fn());
  return !$("#news").hidden;
};
check($("#news").hidden && !wide(3440) && !wide(1031) && !wide(360), "news closed at every width");
$("#toggleNews").onclick();
check(!$("#news").hidden && $("#workspace").inert && !storage.has("cardinals:newsTab"), "news covers a narrow page");
newsItems(".pill")[0].onclick();
check($("#news").hidden && !$("#workspace").inert, "a choice in the news leads back to the page");
$("#toggleNews").onclick();
$("#dialog").open = true;
escape();
check(!$("#news").hidden, "Escape closes an open dialog first");
$("#close").onclick();
escape();
check($("#news").hidden && !storage.has("cardinals:newsTab"), "Escape closes the news over a narrow page");
wide(1440);
$("#toggleNews").onclick();
check(storage.get("cardinals:newsTab") === "open" && wide(1100) && !wide(1030) && wide(1440), "an open column is remembered");
// Escape closes what opened last.
$("#keyToggle").onclick();
escape();
check($("#mapKey").hidden && !$("#news").hidden, "first the key");
escape();
check($("#news").hidden && storage.get("cardinals:newsTab") === "closed" && !wide(3440) && !wide(1440), "then the news, and that is remembered");
// The address of an item opens the news at any width and changes neither what is remembered nor the page behind.
load("#list/RW/bounds/down/plg/-/dra/all");
for (const width of [1440, 360]) {
  for (const address of ["#news/" + slugs[5], "#news", "#news/unknown", "#news/F/bounds"]) {
    wide(width);
    load(address);
    check(!$("#news").hidden && query(".listed.active")[0].dataset.entry === "RW" && storage.get("cardinals:newsTab") === "closed", address + " at " + width);
    $(".newsTop").all().find((n) => n.matches(".closeNews")).onclick();
    check($("#news").hidden && location.hash.startsWith("#list/RW/"), "closed, the address is that of the page");
    storage.set("cardinals:newsTab", "closed");
  }
}
wide(1440);
load("#map/F/bounds/down/plg");
$("#toggleNews").onclick();
check(!$("#news").hidden, "show news");
console.error("News sources, filters, widths and visibility passed");

// Simulate pointer capture at known panel widths, exercising the page's handlers.
const leftGrip = $(".splitter"), rightGrip = $("#newsSplitter");
const mainGrid = () => $("main").style.gridTemplateColumns;
const pointer = (handle, type, clientX, pointerId = 7) =>
  handle["on" + type]({ type, pointerId, isPrimary: true, button: 0, clientX });
const pressKey = (handle, key, mods = {}) => {
  let prevented = false;
  handle.onkeydown({ key, ...mods, preventDefault: () => prevented = true });
  return prevented;
};
$("#workspace").width = 900;
$("#detail").width = 760;
$("#news").width = 300;
check(!mainGrid(), "automatic default tracks");
pointer(leftGrip, "pointerdown", 900);
check(leftGrip.capture === 7 && leftGrip.classList.contains("dragging"), "capture");
pointer(leftGrip, "pointermove", 950, 8);
check(!mainGrid(), "ignore other pointers");
pointer(leftGrip, "pointermove", 980);
check(mainGrid() === "minmax(400px,980fr) var(--grip) minmax(300px,680fr) var(--grip) minmax(240px,300fr)", "drag left divider");
pointer(leftGrip, "pointerup", 980);
pointer(leftGrip, "lostpointercapture", 980);
check(!leftGrip.classList.contains("dragging"), "release");
const savedLayout = mainGrid();
$("#workspace").width = 980;
$("#detail").width = 680;
pointer(rightGrip, "pointerdown", 1660);
pointer(rightGrip, "pointermove", 2500);
check(mainGrid().includes("980fr)") && mainGrid().includes("740fr)") && mainGrid().endsWith("240fr)"), "clamp news");
pointer(rightGrip, "pointercancel", 2500);
check(mainGrid() === savedLayout && !rightGrip.classList.contains("dragging"), "cancel restores");
pointer(rightGrip, "pointerdown", 1660);
pointer(rightGrip, "pointerup", 1520);
const withNews = mainGrid();
check(withNews.includes("540fr)") && withNews.endsWith("440fr)"), "resize news");
$("#toggleNews").onclick();
check(!mainGrid() && rightGrip.hidden, "two panels use independent defaults");
$("#detail").width = 992;
check(!pressKey(leftGrip, "ArrowLeft", { metaKey: true }) && !mainGrid(), "browser shortcuts");
check(pressKey(leftGrip, "ArrowLeft") && mainGrid().includes("968fr)"), "arrow key resize");
pressKey(leftGrip, "End");
check(mainGrid().endsWith("300fr)"), "minimum detail");
pressKey(leftGrip, "Home");
check(mainGrid().startsWith("minmax(400px,400fr)") && mainGrid().endsWith("1572fr)"), "minimum chart");
$("#toggleNews").onclick();
check(mainGrid() === withNews && !rightGrip.hidden, "restore three panels");
// Landmarks keep the two columns and their divider. A principle has one column.
location.hash = "#map/w";
events.hashchange();
const inner = () => $("#detail").querySelector(".columns");
const [facts, innerGrip, bounds] = inner().children;
facts.width = 415;
bounds.width = 465;
pointer(innerGrip, "pointerdown", 415);
pointer(innerGrip, "pointerup", 475);
location.hash = "#map/F";
events.hashchange();
check(!inner(), "one column for a principle");
location.hash = "#map/h";
events.hashchange();
check(inner().style.gridTemplateColumns === "minmax(280px,475fr) var(--grip) minmax(280px,405fr)", "inner widths survive navigation");
check(mainGrid() === withNews, "outer widths survive navigation");
leftGrip.ondblclick({});
check(!mainGrid() && inner().style.gridTemplateColumns, "outer reset independent of inner split");
pressKey(inner().children[1], "Enter");
check(!inner().style.gridTemplateColumns, "inner reset");
$("#toggleNews").onclick();
check(mainGrid().endsWith("1572fr)"), "restore two panels");
storage.set("cardinals:panelWidthsWithNews", "[1,-1,0]");
$("#toggleNews").onclick();
check(!mainGrid(), "ignore damaged preferences");
console.error("Panel drags, cancellation, minimums, keyboard, navigation, reset and saved widths passed");

// At 125% a drag of 100 screen pixels moves a divider by 80 layout pixels.
document.documentElement = new Stub("html");
location.pathname = "/";
storage.set("cardinals:zoom:/", "110");
const render = events.hashchange; // zoom.js listens to the same event
await module("app/zoom.js");
function zoomKey(key, mods = {}) {
  let prevented = false;
  events.keydown({ key, metaKey: true, ...mods, preventDefault: () => prevented = true });
  return prevented;
}
check(globalThis.pageZoom() === 1.1 && zoomKey("+") && globalThis.pageZoom() === 1.25, "restore and zoom map");
check(!zoomKey("ArrowLeft") && !zoomKey("+", { ctrlKey: true }), "browser keys pass through");
$("#workspace").width = 1125;
$("#detail").width = 950;
$("#news").width = 375;
pointer(leftGrip, "pointerdown", 1125);
pointer(leftGrip, "pointerup", 1225);
check(mainGrid() === savedLayout, "zoomed drag matches normal layout");
location.pathname = "/review/finite-stars.html";
globalThis.pageZoomSync();
check(globalThis.pageZoom() === 1 && zoomKey("-") && globalThis.pageZoom() === 0.9, "reading zoom is independent");
location.pathname = "/index.html";
globalThis.pageZoomSync();
check(globalThis.pageZoom() === 1.25 && zoomKey("0") && !storage.has("cardinals:zoom:/"), "reset map");
console.error("Independent zoom levels and zoomed panel drag passed");

// Every source note of a landmark is a link to its typeset page, or plain words where there is no page. Nothing opens a
// window with the text as it was typed.
events.hashchange = render;
const offered = new Set(), isNote = (key, n) => sources[key].page ? n.tag === "a" && n.href === sources[key].page : n.tag === "span" && !n.href && n.textContent.endsWith("(not yet published)");
for (const row of rows) {
  load("#map/" + row.id + "/bounds/down/plg/-/dra/all");
  const list = $("#detail").querySelector(".sources").children, keys = row.refs.filter((k) => sources[k]);
  for (const key of keys) {
    check(list.some((n) => n.textContent.startsWith(sources[key].label) && isNote(key, n)), row.id + ": source " + key);
    offered.add(key);
  }
  check(!list.some((n) => n.tag === "button"), row.id + ": a source that is a button");
}
check(Object.values(sources).filter((s) => !s.page).length === 1 && Object.values(sources).every((s) => Object.keys(s).every((k) => ["label", "title", "later", "page"].includes(k))), "one note without a page, and no branch or path of an original");
load("#origins/F");
for (const [, , , explanation, key] of origins) {
  if (sources[key]) check(query(".note").some((n) => n.textContent.startsWith(explanation) && isNote(key, n)), "origin: " + explanation);
}
$("#toggleNews").onclick();
$("#newsFilters").children[0].onclick();
for (const [i, n] of newsItems(".newsRead").entries()) {
  const key = findings[i][4];
  check(!sources[key] || isNote(key, n), "note of the news " + slugs[i]);
}
$("#help").onclick();
check($("#content").all().filter((n) => n.href?.startsWith("note/")).length === 4, "notes in the guide");
// The links to the repository on GitHub follow the switch: in the guide and the key here, in the panels below.
const { leanFiles } = await (await serve(base + "data/site.json")).json(), toGitHub = (n) => n.href?.startsWith("https://github.com/tsvibt/");
check($("#content").all().filter(toGitHub).map((n) => n.href).join() === (leanFiles ?? ""), "the Lean packages in the guide");
$("#close").onclick();
check([...storage.keys()].every((k) => k.startsWith("cardinals:")), "storage keys");
for (const [key, [label, url]] of Object.entries(references)) {
  check(label && (/^https:\/\//.test(url) || /^review\/[a-z-]+\.html/.test(url)), "address of " + key);
}

// The panel of each principle: the order of the parts, the row of buttons, every
// bound and question of the record once, and links that lead somewhere.
const site = await (await serve(base + "data/site.json")).json();
const core = await module("app/core.js"), { showBound } = await module("app/principle.js");
const shape = (n) => n.tag === "#text" ? n.textContent : (n.textContent ?? "") + n.children.map(shape).join("");
const ends = (tree) => tree.map((n) => typeof n === "string" ? n : ends(n.slice(2))).join("");
const noteLink = new Set(Object.values(sources).flatMap((s) => s.page ?? []));
function panelTest(p, record, where) {
  const all = panel(), heads = all.filter((n) => ["h2", "h3"].includes(n.tag)).map((n) => n.textContent);
  const wanted = [p.name, "Definition", "Strength bounds", "Lean", ...(record.related.length ? ["Related principles"] : [])];
  check(heads.join("|") === wanted.join("|"), where + ": headings " + heads);
  const last = bodyOf().children.findIndex((n) => n.matches(".principleFolds"));
  check(last < 0 || bodyOf().children.slice(last).every((n) => n.matches(".principleFolds,.principleFoot")), where + ": the folds come last");
  check(all.filter((n) => n.matches(".bound")).length === record.bounds.length + record.questions.length + record.problems.length, where + ": bounds");
  const whole = shape(bodyOf());
  check(record.statement.length ? whole.includes(ends(record.statement)) : whole.includes("Statement not yet written up here."), where + ": statement");
  check(!/\[\[|\[object|NaN/.test(whole), where + ": a stray mark");
  check(!whole.includes(p.summary), where + ": the old description");
  for (const b of record.bounds.filter((b) => b.checked === "draft")) {
    const group = all.filter((n) => n.matches(".boundGroup")).find((g) => shape(g).includes(ends(b.claim)) && g.children[0].textContent !== "Proved");
    check(group, where + ": a draft stands apart from what is proved");
  }
  for (const a of all.filter((n) => n.tag === "a")) {
    const [, view, id] = a.href?.match(/^#(map|literature|list)\/([^/]+)/) ?? [];
    check(view ? entries.includes(id) : noteLink.has(a.href?.split("#")[0]) || a.href?.startsWith("review/") || /^https:/.test(a.href) && a.rel === "noopener noreferrer",
      where + ": link " + a.href);
  }
}
load("#map/F");
check($("#mapKey").all().filter(toGitHub).map((n) => n.href).join() === (leanFiles ?? ""), "the Lean packages in the key");
// Bounds of the records at a landmark where no bar of that kind ends, and why. Any other one is a disagreement.
const beside = new Map([
  ["F paper upper rankB", "sharper than the end of the bar, which stays at the landmark that most texts name"],
  ["F lean lower pcma", "weaker than the end of the bar"],
  ["F lean lower base", "weaker than the end of the bar"],
  ["DD paper lower pa", "checked, and weaker than the draft at the end of the bar"],
  ["LT paper upper I3", "published, and weaker than the later equivalence"],
  ["LT paper lower pa", "checked, and weaker than the later equivalence"],
]);
for (const p of principles) {
  load("#map/" + p.id);
  check(site.records[p.id]?.file && site.records[p.id].name === p.name, p.id + " has a record");
  panelTest(p, ready(p), p.id);
  const proofs = ready(p).bounds.filter((b) => b.how === "Lean-checked"), there = panel().filter(toGitHub).map((n) => n.href);
  if (!leanFiles) check(!there.length, p.id + ": a link to a repository that is not public");
  else {
    const page = ready(p).page?.path;
    check(!page || there.includes("https://github.com/tsvibt/large-cardinals/blob/main/" + page), p.id + ": its page in the repository");
    const lines = panel().filter((n) => n.matches(".leanLine")).flatMap((n) => n.children).filter(toGitHub);
    const more = ready(p).lean?.theorems ?? [];
    check(lines.length === 2 * proofs.length + more.length && lines.every((n) => /\.lean#L\d+$/.test(n.href)), p.id + ": a link for each theorem, and for the theorem of a bound also in the part on Lean");
  }
  // The map and the panel say the same: each end of a bar is a bound of that kind in the record.
  const { bounds, questions } = ready(p);
  // No heading calls a statement refuted that its text calls true, and no bound leans on words of another one.
  for (const x of ready(p).problems) {
    check(x.kind !== "counterexample to the printed text" || !/trivial reason|elementary proof|cannot both hold/.test(ends(x.text)), p.id + ": a problem under the wrong heading");
  }
  check(!bounds.some((b) => b.assumes && /^The same\b/.test(ends(b.assumes))), p.id + ": an assumption that names another bound");
  check(!/\bSRP\b/.test(shape(bodyOf())) || shape(bodyOf()).includes("SRP, the stationary Ramsey scheme, is ZFC with"), p.id + ": SRP is not described");
  const told = [...questions.map((q) => ["goal", "exact", q.at, true]),
    ...bounds.map((b) => [b.status !== "proved" ? "goal" : b.how === "Lean-checked" ? "lean" : "paper", b.side, b.at, b.main])];
  // And the other way: a main bound or a Lean bound at a landmark is an end of a bar of that kind.
  bounds.forEach((b, i) => {
    const [kind, side, at, first] = told[questions.length + i];
    if (b.status !== "proved" || !at || !first && kind !== "lean") return;
    const drawn = p.ranges.some((r) => r.kind === kind && (side !== "lower" && r.top === at || side !== "upper" && r.bottom === at || r.exact && r.top === at));
    const name = [p.id, kind, side, at].join(" ");
    check(drawn || beside.has(name), name + ": a bound of the record that the map draws elsewhere");
    if (!drawn) beside.set(name, true);
  });
  // The lower end that the map draws hollow is called conditional in the panel.
  for (const r of p.ranges.filter((r) => r.conditional)) {
    check(panel().some((n) => n.matches(".bound") && n.dataset.kind === r.kind && n.dataset.at === r.bottom && n.all().some((x) => x.matches(".quiet") && shape(x).includes("conditional"))), p.id + ": a hollow end is conditional in the panel");
  }
  for (const r of p.ranges) {
    for (const [side, at] of [["upper", r.top], ["lower", r.bottom]]) {
      check(!at || told.some(([kind, s, place, first]) => first && kind === r.kind && [side, "exact"].includes(s) && place === at), `${p.id}: the ${side} end of its ${r.kind} bar at ${at} is not in its record`);
      // A tick stands where every main bound of that kind is checked, unless the end is hollow. Elsewhere there is none.
      const main = bounds.filter((b) => b.main && b.status === "proved" && b.at === at && [side, "exact"].includes(b.side) && (b.how === "Lean-checked") === (r.kind === "lean"));
      const sure = r.kind !== "goal" && main.length > 0 && main.every((b) => ["checked by a second reader", "Lean-checked"].includes(b.checked));
      const hollow = side === "lower" && r.conditional;
      if (!p.status) check((r.checked === side || r.checked === "both") === (!!at && sure && !hollow), `${p.id}: the tick at the ${side} end of its ${r.kind} bar does not agree with its record`);
    }
  }
  const row = panel().filter((n) => n.matches(".memberId")), codes = row.map((a) => a.textContent).join(" ");
  for (const a of row) {
    load(a.href);
    check(panel().find((n) => n.matches(".code")).textContent === a.textContent, p.id + ": the button " + a.textContent);
    const there = panel().filter((n) => n.matches(".memberId"));
    check(there.filter((b) => b.attributes["aria-current"]).map((b) => b.textContent).join() === a.textContent, "the current button is marked");
    const back = there.map((b) => b.textContent);
    check(back.includes(p.id) && back.filter((c) => codes.split(" ").includes(c)).join(" ") === codes.split(" ").filter((c) => back.includes(c)).join(" "), p.id + ": one order");
  }
}
check([...beside.values()].every((x) => x === true), "the list of bounds beside the bars has one that is no longer needed");
load("#map/F");
const rowOf = () => panel().filter((n) => n.matches(".memberId")).map((n) => n.textContent).join(" ");
check(rowOf() === "F FC PF Q P", "the row of F");
// The matching bound for a bar: the Lean bound at 2-huge, and not the paper bound.
showBound("F", "lean", "h2");
check(panel().filter((n) => n.matches(".found")).map((n) => n.dataset.kind + " " + n.dataset.at).join() === "lean h2", "the bound of a bar");
// The part on Lean. It stands in every panel, right below the bounds. It opens with one of a few lines, which the key
// explains. It has every theorem of the record once, what each one assumes, what is open, and the builds.
{
  const { leanWords, noLean } = await module("app/record.js"), count = {};
  for (const p of principles) {
    load("#map/" + p.id);
    const { lean, bounds } = ready(p), all = panel(), part = all.filter((n) => n.matches(".leanPart")), proved = bounds.filter((b) => b.how === "Lean-checked");
    check(part.length === 1 && bodyOf().children.indexOf(part[0]) === 2 && bodyOf().children[1].matches(".strengthPart"), p.id + ": the part on Lean is below the bounds");
    const text = shape(part[0]), top = all.find((n) => n.matches(".toLean"));
    count[lean?.extent ?? "none"] = (count[lean?.extent ?? "none"] ?? 0) + 1;
    check((lean?.extent ?? undefined) === core.records[p.id].leanExtent && (lean?.extent === "bounds checked") === proved.length > 0, p.id + ": how far the work in Lean goes");
    if (!lean) {
      check(text === "Lean" + noLean && !top, p.id + ": one line without work in Lean");
      continue;
    }
    const [words, meaning] = leanWords[lean.extent], theorems = part[0].all().filter((n) => n.matches(".leanTheorem"));
    check(text.startsWith("Lean" + words + ". " + meaning) && top.textContent.startsWith(words), p.id + ": its first line, and the line under the name");
    check(theorems.length === proved.length + lean.theorems.length, p.id + ": each theorem once");
    for (const x of [...proved.map((b) => ({ ...b.lean, says: b.claim, assumes: b.assumes })), ...lean.theorems]) {
      const box = theorems.filter((n) => shape(n).includes(ends(x.says)) && n.all().some((c) => c.tag === "code" && c.textContent === x.name));
      check(box.length === 1 && (!x.assumes || shape(box[0]).includes("Assumes: " + ends(x.assumes))), p.id + ": " + x.name);
      check((x.checked === "draft") === shape(box[0]).includes("draft, its build"), p.id + ": a draft says so: " + x.name);
    }
    for (const x of lean.open) check(text.includes(ends(x.text)), p.id + ": what is not in Lean");
    for (const name of lean.packages) check(text.includes("Package " + name + ": " + site.lean.states[name]), p.id + ": the build of " + name);
    check(lean.packages.length && text.endsWith("No human has reviewed the Lean statements."), p.id + ": nobody has reviewed the statements");
    top.onclick();
  }
  check(JSON.stringify(Object.entries(count).sort()) === JSON.stringify([["bounds checked", 4], ["none", 65], ["partly formalized", 2], ["related statement only", 1]]), "work in Lean: " + JSON.stringify(count));
  load("#map/GW");
  const lean = panel().find((n) => n.matches(".leanPart")), names = lean.all().filter((n) => n.tag === "code").map((n) => n.textContent).join(" ");
  check(/numbered_iff.*gw_two_of_sequences/.test(names) && shape(lean).includes("Not in Lean") && shape(lean).includes("Vopěnka"), "GW: its theorems, and what is open");
  const key = shape($("#mapKey").all().find((n) => n.matches(".keyLean")));
  for (const [words, meaning] of Object.values(leanWords)) check(key.includes(words) && key.includes(meaning), "key: " + words);
  check(key.includes("No Lean work yet") && $("#mapKey").all().filter((n) => n.matches(".leanTag")).length === 1, "key: no work in Lean, and the small frame");
  const framed = (list) => list.filter((n) => n.all().some((x) => x.matches(".leanTag"))).map((n) => n.matches(".listed") ? n.dataset.entry : n.textContent || shape(n));
  load("#list/F/bounds/down/plg");
  check(framed(query(".listed")).sort().join() === "FC,UNF", "list: the small frame");
  $("#find").onclick();
  const found = framed($("#content").all().filter((n) => n.matches(".jump")));
  check(found.length === 2 && ["FC", "UNF"].every((id) => found.some((name) => name.includes(id))), "search: the small frame");
  $("#close").onclick();
}
// The class of each statement beside its name, in the panel, in the lists and in the search. An entry has one, or its
// record says why not.
{
  const marks = { Pi: "Π", Sigma: "Σ" }, names = ["zero", "one", "two", "three", "four"];
  const plainForm = (tag) => tag && tag.all().filter((n) => ["mi", "mn"].includes(n.tag)).map(shape).join("");
  const wanted = (p) => {
    const given = core.records[p.id].class, [letter, high, low] = given?.split(/[\^_]/) ?? [];
    return given && { text: marks[letter] + low + high, name: [letter, names[high], names[low]].join(" ") };
  };
  const same = (holder, p, where) => {
    const tags = holder.all().filter((n) => n.matches(".classTag")), right = wanted(p);
    check(tags.length === (right ? 1 : 0), where + ": one class for " + p.id);
    check(!right || plainForm(tags[0]) === right.text && tags[0].attributes["aria-label"] === right.name, where + ": the class of " + p.id);
  };
  let classed = 0;
  for (const p of principles) {
    load("#map/" + p.id);
    const { complexity } = ready(p), files = shape($("#detail").all().find((n) => n.dataset.fold === "files"));
    check((complexity.written ?? undefined) === core.records[p.id].class, p.id + ": class of the index");
    check(complexity.written ? complexity.stated || complexity.text.length : files.includes("not yet classified") && complexity.text.length, p.id + ": a class with its reason, or why there is none");
    check(!complexity.text.length || files.includes(ends(complexity.text)), p.id + ": the reason is in the panel");
    same($("#detail").querySelector(".principleHead"), p, "panel");
    for (const line of panel().filter((n) => n.matches(".relative"))) {
      const other = principles.find((x) => x.id === line.children[0].textContent);
      if (other) same(line, other, "related to " + p.id);
    }
    classed += !!complexity.written;
  }
  check(classed === 68, "statements with a class: " + classed);
  load("#list/F/bounds/down/plg");
  for (const a of query(".listed")) same(a, principles.find((p) => p.id === a.dataset.entry), "list");
  load("#literature/LT/bounds/down/plg/-/dra/all/all");
  for (const a of query(".report")) same(a, principles.find((p) => p.id === a.href.split("/")[1]), "literature");
  $("#find").onclick();
  const found = $("#content").all().filter((n) => n.matches(".jump"));
  check(found.length === principles.length + rows.length, "the search lists everything");
  principles.forEach((p, i) => same(found[i], p, "search"));
  check(found.slice(principles.length).every((n) => !n.querySelector(".classTag")), "a landmark has no class");
  $("#close").onclick();
  load("#map/F/-/down/plg/-/dra/all");
  for (const head of query(".head")) check(!head.dataset.members || !head.querySelector(".classTag"), "no class on a box with several entries");
}
// What differs from the base statement is marked, and the switch is remembered.
{
  const marked = principles.filter((p) => ready(p).base), where = () => $("#detail").all().find((n) => n.matches(".differences"));
  check(marked.map((p) => p.id).sort().join(" ") === "A1 E2 ETW FD FM IM KS P Q SH TD", "variants with marks: " + marked.map((p) => p.id));
  for (const p of principles) {
    load("#map/" + p.id);
    check(!!where() === marked.includes(p), p.id + ": the switch for the differences");
    check(panel().some((n) => n.attributes.class === "differs") === marked.includes(p), p.id + ": marks");
    if (where()) check(where().textContent === "Mark differences from " + ready(p).base && where().attributes["aria-pressed"] === "true", p.id + ": on at first");
  }
  load("#map/Q");
  where().onclick();
  check(where().attributes["aria-pressed"] === "false" && storage.get("cardinals:differences") === "off", "the switch goes off");
  load("#map/P");
  check(where().attributes["aria-pressed"] === "false", "and stays off for another entry");
  where().onclick();
  check(where().attributes["aria-pressed"] === "true" && storage.get("cardinals:differences") === "on", "the switch goes on");
}

// A slow answer for an entry that was left is dropped. A failed one can be asked for again.
const real = globalThis.fetch;
let waitingFor = [];
globalThis.fetch = (url) => new Promise((done, fail) => waitingFor.push({ url: String(url), done: () => real(url).then(done), fail }));
// Every record is known by now, so new names stand in for entries that are not.
core.ids.slowA = { ...core.ids.GW, id: "slowA" };
core.ids.slowB = { ...core.ids.TC, id: "slowB" };
core.records.slowA = core.records.GW;
core.records.slowB = core.records.TC;
load("#map/slowA");
load("#map/slowB");
check(waitingFor.length === 2, "two requests");
waitingFor[1].done();
await new Promise((done) => setTimeout(done, 60));
const shownNow = shape(bodyOf());
waitingFor[0].done();
await new Promise((done) => setTimeout(done, 60));
check(shownNow.length > 200 && shape(bodyOf()) === shownNow && shownNow.includes(ends(ready(core.ids.TC).note)), "the slow answer is dropped");
waitingFor = [];
core.ids.slowC = { ...core.ids.GW, id: "slowC" };
core.records.slowC = core.records.GW;
load("#map/slowC");
waitingFor[0].fail(Error("offline"));
await new Promise((done) => setTimeout(done, 20));
check(shape(bodyOf()).includes("This could not be loaded."), "a failed request says so");
bodyOf().all().find((n) => n.textContent === "Try again").onclick();
waitingFor[1].done();
await new Promise((done) => setTimeout(done, 60));
check(bodyOf().querySelector(".definitionPart"), "try again");
globalThis.fetch = real;
// Nothing but the listed tags, attributes and addresses becomes an element.
const { build } = await module("app/record.js");
for (const bad of [["script", {}], ["p", { onclick: "x" }], ["p", { style: "x" }], ["a", { href: "javascript:x" }], ["a", { href: "http://x" }], ["img", {}]]) {
  let refused = false;
  try {
    build([bad]);
  } catch {
    refused = true;
  }
  check(refused, "refused: " + JSON.stringify(bad));
}
console.error("Panels of principles: order, rows, bounds, classes, differences, slow and failed answers passed");
console.error({ notesOfLandmarks: offered.size, sources: Object.keys(sources).length, readingPages: pages.length });
