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
const { sources, pages, news: slugs } = await (await serve(base + "data/site.json")).json();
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
// A link to a reading page is shown exactly when the build has the page.
const readingLink = (key) => $("#detail").all().some((e) => e.href === references[key][1]) ===
  pages.includes(references[key][1].match(/^review\/([a-z-]+)\.html/)[1]);
check(readingLink("reviewRepair"), "direct gap note");
const atlasIds = new Set([...reviewIds, ...projectVariants]);
const reviewPins = principles.filter((p) => atlasIds.has(p.id) && p.ranges.length);
check(reviewPins.length === 11, "nine literature placements and two project variants");
for (const id of ["GT", "DS"]) {
  const r = principles.find((p) => p.id === id).ranges[0];
  check(r.conditional && !r.review && !r.exact && r.top === "usub" && r.bottom === "tsub", id + " conditional");
}
for (const [id, target] of [["FR","srp"], ["K4","srp"], ["SR","srp"], ["IX","mahScheme"]]) {
  const p = literature.find((p) => p.id === id);
  check(p.status === "announced" && p.ranges[0].top === target && p.ranges[0].exact, id + " announcement");
}
check(literature.filter((p) => p.status === "issue").every((p) => !p.ranges.length), "no issue pins");
check(!literature.some((p) => projectVariants.includes(p.id)), "local variants stay in project");
$("#detail").all().find((b) => b.textContent?.startsWith("Show on strength map")).onclick();
events.hashchange();
checkHeads(reviewPins, "review map membership");
check(query(".head.hasIssue.active").length, "GT on review map");
check(query(".groupHead").map((h) => h.dataset.members).join("|") === "FR K4 SR|TD KS", "only review members");
check(query(".pin.conditional").length === 2, "two conditional lower pins");
$("#detail").all().find((b) => b.children[1]?.textContent?.startsWith("DS · Project")).onclick();
events.hashchange();
check(query(".head.active")[0].children[1].textContent === "DS", "GT to DS");
check(readingLink("reviewStars"), "DS proof note");
$("#literature").onclick();
events.hashchange();
check(query(".report").length === reviewIds.size, "return to expanded review");
load("#map/F/bounds/down/plg/-/dra/all");
checkHeads(principles.filter((p) => p.ranges.length), "default view");
check(query(".lane").length === 16, "compact default map");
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
    check($("#detail").children.length >= 2, id);
  }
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
  $("#detail").all().some((n) => n.textContent?.includes("Take R empty")),
  "reason for withholding calibration",
);
load("#literature/ST/bounds/down/plg/-/dra/all/conjecture");
check(query(".report.active")[0].href.startsWith("#literature/ST/"), "deep-link conjecture");
check(query(".report").every((r) => r.querySelector(".badge.lit-conjecture")), "conjecture filter");
check(!query(".report").some((r) => r.href.startsWith("#literature/LT/")), "LT status is specific to Hu");
load("#literature/LT/bounds");
const toMap = $("#detail").all().find((b) => b.textContent?.startsWith("Show on strength map"));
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
    p.ranges.every((r) => r.kind === "paper" && !r.review && (!r.exact || (r.tag && r.top === r.bottom))),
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
  check(query(".literatureTag").length === placed.length - 18, "one book per visible literature box");
  const expectedGroups = ["FR K4 SR IC IM KG UK US", "FE AP BR IX", "PH KM GS HY EW",
    "ET FP 3Q", "EC XM", "FB FD WS", "TD LS KS"];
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
        check(row.href.startsWith("#map/" + id + "/bounds/" + direction), id + " target");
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
    check(head.dataset.hint === p.id + " · " + p.name + (external ? "\n" + statusLabels[p.status] + " · " + p.by : "") +
      ({ issue: "\nAlso: issue in text", conjecture: "\nAlso: conjecture" }[p.extra?.status] ?? ""), "text over " + p.id);
    if (external) {
      check(key.querySelector(".badge.lit-" + p.status), "frame for " + p.status);
      check(
        head.classList.contains("hasConjecture") === (p.extra?.status === "conjecture"),
        "question mark on " + p.id,
      );
    }
  }
  check($("#detail").querySelector(".originLabel").querySelector(".literatureTag"), "book on details");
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
  check(members().length === 8 && members().find((a) => a.attributes["aria-current"]).textContent === "IM", "selection strip");
  members().find((a) => a.textContent === "UK").onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/UK/bounds/" + direction) && query(".lane").length === 16, "switch member in place");
  interval("ET").querySelector(".track").onclick();
  $("#content").children[2].onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/3Q/bounds/") && members().length === 3, "project bar opens picker");
  load("#map/RW/bounds/" + direction + "/p/-/dra/all");
  check(interval("RW") === interval("ET") && members().length === 4, "paper-only RW");
  check(interval("F") === interval("PF") && interval("FC") !== interval("F"), "review check distinguishes otherwise matching pins");
  check(interval("F").querySelector(".pin.review"), "keep reviewed marker");
  $("#layers").querySelector(".lean").onclick();
  events.hashchange();
  check(interval("RW") !== interval("ET") && !members().length && interval("RW").querySelector(".head.active"), "Lean restores separate RW");
  load("#map/PH/statement/" + direction + "/plg/-/dra/literature");
  check(query(".groupHead.active")[0].dataset.members === expectedGroups[2], "1-consistency group deep link");
  check(members().length === 5 && !members().some((a) => a.textContent === "A1"), "Con(PA) stays separate");
  members()[1].onclick();
  events.hashchange();
  check(location.hash.startsWith("#map/KM/statement/"), "preserve selected tab");
  load("#map/IX/bounds/" + direction + "/plg/-/dra/review");
  check(!query(".groupHead.active").length && !members().length, "single visible Mahlo member");
}
load("#map/F/bounds/down/lg/-/dra/all");
check(!query(".literatureTag").length, "paper turned off");
load("#map/FB/bounds/down/plg/-/dra/literature");
checkHeads(placed, "literature filter");
check($("#detail").querySelector(".badge.lit-conjecture"), "published with conjecture");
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
check($("#detail").querySelector(".originLabel").textContent.includes("Our project"), "project detail");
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
      for (const type of ["exact", "conditional", "review", "solo"]) once(".pin." + type);
      once(".stem");
      for (const status of ["published", "claim", "announced", "mixed"]) once(".head.lit-" + status, status === "mixed" ? ".mixedSample" : ".badge.lit-" + status);
      once(".head.hasIssue", ".issueMark");
      once(".head.hasConjecture", ".questionMark");
      once(".side", ".hatchSample");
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
check(
  sources.mahloNote.branch.includes("internalize") && sources.internal.commit === sources.mahloNote.commit,
  "Lean retry sources",
);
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
location.hash = "#literature/GT/bounds/down/plg/-/dra/review/review";
events.hashchange();
const inner = () => $("#detail").querySelector(".columns");
const [facts, innerGrip, bounds] = inner().children;
facts.width = 415;
bounds.width = 465;
pointer(innerGrip, "pointerdown", 415);
pointer(innerGrip, "pointerup", 475);
location.hash = "#map/F/bounds/down/plg";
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

// Every source dialog, opened from a button where the app offers one: a link to the public repository when the
// source has one, a plain statement when it has none.
events.hashchange = render;
const opened = new Set();
const settle = () => new Promise((done) => setTimeout(done, 15));
for (const id of entries) {
  load("#map/" + id + "/bounds/down/plg/-/dra/all");
  for (const b of $("#detail").all().filter((n) => n.tag === "button" && n.matches(".pill") && n.textContent?.endsWith(" ↗"))) {
    b.onclick();
    const key = Object.keys(sources).find((k) => sources[k].title === $(".modalhead h2").textContent);
    check(key, "source of " + b.textContent);
    if (opened.has(key)) continue;
    opened.add(key);
    await settle();
    const shown = $("#content").all();
    const address = shown.find((n) => n.href)?.href;
    check(sources[key].url ? address === sources[key].url : !address, key + " link");
    check(sources[key].url || shown.some((n) => n.textContent === "source text not yet published"), key + " status");
    const text = shown.find((n) => n.tag === "pre");
    check(sources[key].text ? text.textContent.length > 20 && text.textContent !== "Loading…" : !text, key + " text");
  }
}
const offered = new Set(entries.flatMap((id) => { const x = [...rows, ...principles].find((e) => e.id === id); return [x.source, ...(x.refs ?? []), ...(x.ranges ?? []).flatMap((r) => r.refs)]; }).filter((k) => sources[k]));
check([...offered].every((k) => opened.has(k)), "source dialogs not reached: " + [...offered].filter((k) => !opened.has(k)));
check([...storage.keys()].every((k) => k.startsWith("cardinals:")), "storage keys");
for (const [key, [label, url]] of Object.entries(references)) {
  check(label && (/^https:\/\//.test(url) || /^review\/[a-z-]+\.html/.test(url)), "address of " + key);
}
console.error({ sourceDialogs: opened.size, sources: Object.keys(sources).length, readingPages: pages.length });
