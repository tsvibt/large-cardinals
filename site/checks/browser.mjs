// Open the built site in Chrome, visit every view and entry, and report every error, blocked load and outside request.
// Started by run.py, which starts Chrome with a throwaway profile:
//     deno run ... site/checks/browser.mjs URL DEBUGGING_ADDRESS SCREENSHOT_FOLDER URL_OF_THE_SECOND_BUILD
// The second build has the other value of the switch for links to the repository on GitHub (switched.py).
// Prints one JSON object. Built-in functions only. Written by Claude (claude-opus-5-6), 31 December 2026.
const [main, debugging, shots, second] = Deno.args;
let base = main;
const problems = [], requests = new Set(), pictures = [];
const sleep = (ms) => new Promise((done) => setTimeout(done, ms));

// Remarks of Chrome that are no errors: a name for every input field (for form filling, and there are no forms), and
// a note that the back button skips addresses set by a script without a click (this script does that).
const advice = ["FormEmptyIdAndNameAttributesForInputError", "NavigationEntryMarkedSkippable"];
let target;
for (let i = 0; !target && i < 100; i++) {
  try {
    target = (await (await fetch(`${debugging}/json/list`)).json()).find((t) => t.type === "page");
  } catch { /* Chrome is still starting. */ }
  if (!target) await sleep(150);
}
if (!target) throw Error("Chrome did not open its debugging port");
const socket = new WebSocket(target.webSocketDebuggerUrl);
await new Promise((done, fail) => (socket.onopen = done, socket.onerror = fail));
let loads = 0, serial = 0, where = "start";
const waiting = new Map(), listeners = {};
const report = (kind, text) => problems.push({ where, kind, text: String(text).slice(0, 400) });
socket.onmessage = ({ data }) => {
  const m = JSON.parse(data), p = m.params;
  if (m.id) {
    const [done, fail] = waiting.get(m.id);
    waiting.delete(m.id);
    return m.error ? fail(Error(m.error.message)) : done(m.result);
  }
  listeners[m.method]?.(p);
  if (m.method === "Runtime.exceptionThrown") report("exception", p.exceptionDetails.exception?.description ?? p.exceptionDetails.text);
  if (m.method === "Runtime.consoleAPICalled" && ["error", "warning", "assert"].includes(p.type)) {
    report("console " + p.type, p.args.map((a) => a.value ?? a.description).join(" "));
  }
  if (m.method === "Runtime.bindingCalled") report("policy violation", p.payload);
  if (m.method === "Log.entryAdded" && ["error", "warning"].includes(p.entry.level)) report("log " + p.entry.level, p.entry.text + " " + (p.entry.url ?? ""));
  if (m.method === "Audits.issueAdded" && !advice.includes(p.issue.details.genericIssueDetails?.errorType)) report("issue", JSON.stringify(p.issue));
  if (m.method === "Network.requestWillBeSent") {
    requests.add(p.request.url.split("#")[0]);
    if (!p.request.url.startsWith(base)) report("outside request", p.request.url);
  }
  if (m.method === "Network.responseReceived" && p.response.status >= 400) report("status " + p.response.status, p.response.url);
  if (m.method === "Network.loadingFailed" && !p.canceled) report("failed load", p.errorText + " " + (p.blockedReason ?? ""));
};
const send = (method, params = {}) =>
  new Promise((done, fail) => {
    waiting.set(++serial, [done, fail]);
    socket.send(JSON.stringify({ id: serial, method, params }));
  });
async function evaluate(code) {
  const r = await send("Runtime.evaluate", { expression: `(async () => { ${code} })()`, awaitPromise: true, returnByValue: true });
  if (r.exceptionDetails) throw Error(where + ": " + (r.exceptionDetails.exception?.description ?? r.exceptionDetails.text));
  return r.result.value;
}
function expect(value, text) {
  if (!value) report("check", text);
}
async function open(address) {
  where = address;
  await send("Page.navigate", { url: "about:blank" });
  const loaded = new Promise((done) => listeners["Page.loadEventFired"] = done);
  await send("Page.navigate", { url: base + address });
  await loaded;
  loads++;
  await sleep(250);
}
async function picture(name) {
  const { data } = await send("Page.captureScreenshot", { format: "png" });
  await Deno.writeFile(`${shots}/${name}.png`, Uint8Array.from(atob(data), (c) => c.charCodeAt(0)));
  pictures.push(name + ".png");
}

for (const domain of ["Page", "Runtime", "Log", "Network", "Audits"]) await send(domain + ".enable");
await send("Runtime.addBinding", { name: "reportViolation" });
await send("Page.addScriptToEvaluateOnNewDocument", {
  source: `document.addEventListener("securitypolicyviolation", (e) => reportViolation(e.violatedDirective + " " + e.blockedURI + " " + e.sourceFile + ":" + e.lineNumber));`,
});
await send("Emulation.setDeviceMetricsOverride", { width: 1440, height: 900, deviceScaleFactor: 1, mobile: false });

// First visits. Each is a fresh load of the address.
const first = {
  "": "default", "index.html": null,
  "#map/F/bounds/down/plg/-/dra/all": "strength",
  "#map/F/bounds/up/plg/all/dra/all": "strength-expanded-reversed",
  "#map/GT/bounds/down/plg/-/dra/review": "strength-review",
  "#map/RW/statement/down/l/-/-/project": "strength-lean",
  "#map/w/bounds/down/plg/-/dra/all": "landmark",
  "#literature/LT/bounds/down/plg/-/dra/all/all": "literature",
  "#literature/GT/bounds/down/plg/-/dra/review/review": "literature-review",
  "#implications/e/from/down/plg/-/dra": "implications-from",
  "#implications/w/to/down/plg/-/dra": "implications-to",
  "#implications/v/catalogue": "implications-catalogue",
  "#origins/F/history": "origins",
  "#list/RW/bounds/down/plg/-/dra/all/all": "list",
  "#nonsense/__proto__/x": null,
};
for (const [hash, name] of Object.entries(first)) {
  await open(hash);
  const seen = await evaluate(`return { chart: document.querySelector("#chart").children.length, text: document.querySelector("#chart").textContent.slice(0, 60),
    detail: document.querySelector("#detail").textContent.length, news: document.querySelectorAll("#newsList .finding").length, styled: [...document.styleSheets].reduce((n, s) => n + s.cssRules.length, 0) }`);
  expect(seen.chart && seen.detail > 50 && !seen.text.startsWith("Could not load"), "chart or detail is empty: " + JSON.stringify(seen));
  expect(seen.news > 10, "news is empty");
  expect(seen.styled > 100, "style sheet missing");
  if (name) await picture(name);
}

// Every entry in every view and tab, by changing the address inside one page.
await open("#map/F");
where = "all addresses";
const visited = await evaluate(`
  const catalog = await import(${JSON.stringify(base + "data/catalog.js")}), lit = await import(${JSON.stringify(base + "data/literature.js")});
  const list = [], ids = [...catalog.rows, ...catalog.principles].map((x) => x.id);
  for (const id of ids) for (const tab of ["bounds", "statement", "history"]) list.push(["map", id, tab, "down/plg/-/dra/all"]);
  for (const p of lit.literature) list.push(["literature", p.id, "bounds", "down/plg/-/dra/all/all"]);
  for (const s of ["all", "review", ...Object.keys(lit.statusLabels)]) list.push(["literature", "GT", "bounds", "down/plg/-/dra/all/" + s]);
  for (const r of catalog.rows) for (const tab of ["from", "to", "catalogue"]) list.push(["implications", r.id, tab, "down/plg/-/dra"]);
  for (const p of catalog.principles) list.push(["list", p.id, "bounds", "down/plg/-/dra"]);
  for (const way of ["up", "down"]) for (const kinds of ["p", "l", "g", "pl"]) list.push(["list", "F", "bounds", way, kinds].join("/").split("/"));
  for (const p of catalog.principles) list.push(["origins", p.id, "history", "down/plg/-/dra"]);
  for (const scope of ["all", "project", "literature", "review"]) for (const way of ["up", "down"]) for (const open of ["-", "all"])
    for (const kinds of ["p", "l", "g", "pl", "plg"]) list.push(["map", "F", "bounds", [way, kinds, open, "dra", scope].join("/")]);
  const { leanFiles } = await (await fetch(${JSON.stringify(base + "data/site.json")})).json(), closed = new Set();
  const empty = [], told = new Set(), flat = (text) => text.replace(/\\s+/g, " ");
  // The one-sentence description of an entry is nowhere on the page, also not in the text over a name. The first words
  // of a whole statement are no description, so a statement that begins with the sentence is taken out first.
  const said = catalog.principles.map((p) => [p.id, flat(p.summary)]), whole = catalog.principles.map((p) => flat(p.statement)).filter((s) => said.some(([, d]) => s.includes(d)));
  for (const parts of list) {
    location.hash = "#" + parts.join("/");
    await new Promise((done) => setTimeout(done, 110)); // Chrome drops address changes faster than 200 in 10 seconds
    if (location.hash !== "#" + parts.join("/")) empty.push("not reached: " + parts.join("/"));
    if (!document.querySelector("#chart").children.length || !document.querySelector("#detail").children.length) empty.push(location.hash);
    let text = flat([document.body.textContent, ...[...document.querySelectorAll("[data-hint]")].map((e) => e.dataset.hint)].join(" "));
    for (const s of whole) text = text.replaceAll(s, "");
    for (const [id, d] of said) if (text.includes(d)) told.add(id + " at " + parts.slice(0, 3).join("/"));
    if (!leanFiles && document.querySelector("a[href^='https://github.com/tsvibt/']")) closed.add(parts.slice(0, 3).join("/"));
  }
  return { count: list.length, empty, told: [...told], said: said.length, closed: [...closed] };`);
expect(!visited.empty.length, "empty views " + visited.empty.slice(0, 5));
expect(visited.said === 72 && !visited.told.length, "one-sentence descriptions on the page: " + visited.told.slice(0, 8));
expect(!visited.closed.length, "links to a repository that is not public: " + visited.closed.slice(0, 8));

// The address of every principle in capital and in small letters selects it. Three landmarks have such a code in small
// letters as their own id, and keep their address.
where = "letter case";
const cases = await evaluate(`
  const { rows, principles } = await import(${JSON.stringify(base + "data/catalog.js")}), landmarks = new Map(rows.map((r) => [r.id, r])), wrong = [], kept = [];
  const spellings = principles.flatMap((p) => [...new Set([p.id, p.id.toUpperCase(), p.id.toLowerCase(), p.id.replace("+", "%2B")])].map((text) => [p, text]));
  for (const [p, text] of spellings) {
    location.hash = "#map/" + text;
    await new Promise((done) => setTimeout(done, 110));
    const landmark = landmarks.get(text), code = document.querySelector("#detail .nameLine .code")?.textContent;
    if (landmark) kept.push(text);
    if (landmark ? code || document.querySelector("#detail h2").textContent !== landmark.name : code !== p.id) wrong.push(text + " shows " + code);
  }
  return { principles: principles.length, spellings: spellings.length, kept: kept.sort().join(), wrong };`);
expect(cases.principles === 72 && cases.spellings > 140 && cases.kept === "ds,s,sh" && !cases.wrong.length, "addresses in capital and small letters: " + JSON.stringify(cases));
for (const [address, code] of [["#map/fc", "FC"], ["#map/FC", "FC"], ["#map/lp+", "LP+"], ["#map/3q", "3Q"], ["#list/fc", "FC"]]) {
  await open(address);
  const shown = await evaluate(`return document.querySelector("#detail .nameLine .code")?.textContent`);
  expect(shown === code, "first visit shows " + shown);
}

// The things a visitor presses.
where = "dialogs and controls";
await open("#map/F/bounds/down/plg/-/dra/all");
where = "dialogs and controls";
const press = (code) => evaluate(`const $ = (s) => document.querySelector(s), all = (s) => [...document.querySelectorAll(s)], wait = (ms) => new Promise((done) => setTimeout(done, ms)); ${code}`);
expect(await press(`$("#help").click(); return $("#dialog").open && $("#content").textContent.length > 500`), "guide");
await picture("guide");
expect(await press(`$("#close").click(); $("#find").click(); const i = $("#content input"); i.value = "woodin"; i.dispatchEvent(new Event("input")); return all("#content .jump").length > 1`), "search");
await picture("search");
expect(await press(`$("#close").click(); location.hash = "#map/w/-/down/plg/-/dra/all"; await wait(200); const a = $("#detail .sources a[href^='note/']"); a.click(); return !!a`), "link to a source note");
await sleep(800);
expect(await evaluate(`return /\\/note\\/\\w+\\.html$/.test(location.pathname) && document.querySelector("article .provenance") && !document.body.textContent.includes("$$") ? 1 : 0`), "the page of a source note");
await picture("source");
await evaluate(`history.back()`);
await sleep(800);
expect(await press(`return location.hash.startsWith("#map/w/") && $("#detail h2").textContent === "Woodin" && !!$("#detail .sources")`), "back from a source note to the same entry");
// The same from the panel of a principle, from the news and from Origins. The way back leads to the same entry.
for (const [name, address, before, link] of [
  ["panel", "#map/Q/-/down/plg/-/dra/all", `$("#detail [data-fold=sources]").open = true;`, "#detail [data-fold=sources] a[href^='note/']"],
  ["news", "#map/LT/-/down/plg/-/dra/all", `if ($("#news").hidden) $("#toggleNews").click(); await wait(100);`, "#news .newsRead[href^='note/']"],
  ["origins", "#origins/RW/-/down/plg/-/dra/all", "", "#chart a.note[href^='note/']"],
]) {
  await open(address);
  const from = await press(`for (let i = 0; i < 30 && $("#detail [aria-busy]"); i++) await wait(100); ${before} const a = $(${JSON.stringify(link)}), h = $("#detail h2").textContent; a?.click(); return a && { hash: location.hash, h, to: a.href }`);
  await sleep(800);
  const there = await evaluate(`return { at: location.href, text: !!document.querySelector("article h1") && !!document.querySelector("article .status") && !!document.querySelector("#about-this-text") }`);
  expect(from && there.at === from.to && there.text, `${name}: a source opens its typeset page: ${JSON.stringify([from, there])}`);
  await evaluate(`history.back()`);
  await sleep(1000);
  const back = await evaluate(`return { hash: location.hash, h: document.querySelector("#detail h2")?.textContent }`);
  expect(from && back.hash === from.hash && back.h === from.h, `${name}: back from a source to the same entry: ${JSON.stringify([from, back])}`);
}
await evaluate(`localStorage.removeItem("cardinals:newsTab")`);
await open("#map/w/-/down/plg/-/dra/all");
where = "dialogs and controls";
expect(await press(`all(".edge")[0].dispatchEvent(new MouseEvent("click", { bubbles: true })); return $("#dialog").open && !!$("#content .proofStep")`), "arrow dialog");
await picture("arrow");
expect(await press(`$("#close").click(); all(".groupHead")[0].click(); return all("#content .groupEntry").length > 1`), "group dialog");
await picture("group");
expect(await press(`$("#close").click(); const n = all(".row").length; $("#fold").click(); await wait(50); const m = all(".row").length; $("#fold").click(); await wait(50); return m > n && all(".row").length === n`), "expand and collapse");
expect(await press(`$("#flip").click(); await wait(50); return !!$(".plot.reversed")`), "order");
expect(await press(`for (const b of all("#newsFilters button")) { b.click(); await wait(20); } all("#newsFilters button")[0].click(); return all("#newsList .finding").length > 10`), "news filters");
expect(await press(`const first = $("#news").hidden; $("#toggleNews").click(); const open = !$("#news").hidden; $("#toggleNews").click(); return first && open && $("#news").hidden`), "news panel");
expect(await press(`const g = $(".splitter"); g.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowRight", bubbles: true })); return !!$("main").style.gridTemplateColumns`), "panel divider");
expect(await press(`const key = (k) => dispatchEvent(new KeyboardEvent("keydown", { key: k, metaKey: true })); key("="); await wait(50); const z = pageZoom(); return z === 1.1`), "page zoom");
await picture("zoomed");
expect(await press(`dispatchEvent(new KeyboardEvent("keydown", { key: "0", metaKey: true })); return pageZoom() === 1`), "zoom reset");
expect(await press(`$("#list").click(); await wait(80); const first = all(".listed").length, top = $("#chart").scrollTop, o = $(".listOrder"); o.value = "lower"; o.dispatchEvent(new Event("change"));
  const e = all(".listed").at(-1), id = e.dataset.entry; e.focus(); e.click(); await wait(80); return first === 24 && top === 0 && location.hash.startsWith("#list/" + id + "/") && $(".listed.active") === document.activeElement && $(".listOrder").value === "lower"`), "list: order, choice and focus");
await picture("list-by-lower-bound");
const keys = await evaluate("return Object.keys(localStorage)");
expect(keys.length > 2 && keys.every((k) => k.startsWith("cardinals:")), "storage keys " + keys);
expect(!(await send("Network.getCookies")).cookies.length, "cookie");
expect(await evaluate(`return !(await navigator.serviceWorker.getRegistrations()).length`), "service worker");
const loose = await evaluate(`return [...document.querySelectorAll("a[target=_blank]")].filter((a) => a.rel !== "noopener noreferrer").length`);
expect(!loose, "links without rel");

// The reading pages and the source notes, with every formula, in a wide and a narrow window.
const { pages, sources, news: slugs } = await (await fetch(base + "data/site.json")).json();
const notes = Object.values(sources).flatMap((s) => s.page ?? []);
const reading = [...pages.map((slug) => [`review/${slug}.html`, "review-" + slug]), ...notes.map((page) => [page, ""])]; // notes without pictures
for (const width of [1440, 414]) {
  await send("Emulation.setDeviceMetricsOverride", { width, height: 900, deviceScaleFactor: 1, mobile: false });
  const size = width === 414 ? "narrow-" : "";
  for (const [address, name] of reading) {
    await open(address);
    const seen = await evaluate(`const page = document.documentElement, formulas = [...document.querySelectorAll(".formula")];
      const middle = formulas[Math.floor(formulas.length / 2)];
      return { text: document.querySelector("article").textContent.length, wide: page.scrollWidth - page.clientWidth, styled: document.querySelectorAll("article [style]").length,
        cut: formulas.filter((f) => f.scrollHeight > f.clientHeight || ["auto", "scroll"].includes(getComputedStyle(f).overflowY)).length, middle: middle ? middle.getBoundingClientRect().top + scrollY : 0 }`);
    expect(seen.text > 500, "reading page is empty");
    expect(seen.wide <= 0, "reading page is wider than the window by " + seen.wide);
    expect(!seen.cut, seen.cut + " formulas cut or with a vertical scroll bar");
    expect(!seen.styled, "style attribute in a reading page");
    if (name) await picture(size + name);
    if (name && seen.middle) {
      await evaluate(`scrollTo(0, ${seen.middle - 300})`);
      await picture(size + name + "-formula");
    }
  }
}

// Every view on many screens, as a first visit with nothing remembered. The tests and what each one means:
const tests = {
  page: "the page is no wider than its window",
  selected: "map, first load: the whole label of the selected entry is on screen",
  names: "map, first load: at least one complete cardinal name is on screen",
  namesRight: "map, scrolled to the far right: a complete cardinal name and the label of an entry are on screen",
  columns: "map, first load from 1440 px up: at least 9 entry columns are on screen",
  news: "first load: the news is closed, and its button is on screen and covers nothing that can be read or pressed",
  newsRemembered: "from 1031 px up: the news opened by hand is open at the next visit, closed by hand it is closed, and an open news of the old version does not count",
  newsAddress: "the address of an item opens the news at it, with the focus on its title, and what is remembered stays",
  mapTop: "map, first load: one line under the header, one row of controls from 1031 px up and two from 768, and nothing below the map. At 1440 the map starts within 130 px",
  overlap: "map, first load and scrolled right: no two cardinal names overlap",
  mapTouch: "touch screens, map: every row, fold button and entry label is at least 36 px wide and high",
  strip: "up to 1030 px: pressing an entry, a box, a row or a bar names it in the strip over the map, the map and the page stay, and the focus is kept; its button leads to the panel and back. Wider: no strip",
  oneTap: "phones, a first visit to the address of a principle: the strip names it and is on screen, and one tap on its text or on its button brings the heading Definition and the text under it into view",
  inSight: "map: an entry or a cardinal that is off the screen, chosen by its address or by a press, comes into view beside the name column and below the strip, and the strip names it",
  key: "map: the key is closed at first, its last line can be reached when it is open, one that goes on below fades out, nothing in it is cut off, and Escape closes it and gives the focus back",
  newsKeeps: "from 1031 px up: the selected entry stays in view when the news column opens and closes",
  links36: "touch screens: links to notes, small pills, the buttons of the relatives and the links to landmarks are at least 36 px high",
  panel: "panel of a principle, at its first, largest and smallest width: one left edge, one block under the other, headings in order, and no formula cut off or wider than its place. At its first width, and at 1280 px beside the open news, no formula has to be scrolled",
  lean: "the line on Lean under the name leads to the part on Lean. The names of theorems there are whole, and on touch screens they and that line are at least 32 px high",
  parts: "an older address that names the bounds, the statement or the history shows that part; up to 1030 px the page stays at the map",
  barBound: "from 1031 px up: pressing a bar marks its bound in the panel and brings it into view; below, the page stays at the map",
  repository: "the link to the repository on GitHub follows the switch. On: the mark beside the title has its name and its place to press, covers nothing and keeps the header as it was, and the panels, the guide, the key and the notes link to it. Off: nothing of this, and no gap",
  classes: "the form of a principle, such as \u03a0\u2070\u2082, is beside its name in the panel, and no label on the map is wider than its column or leaves its place, also beside the open news",
  classFilter: "map: a button for each form of statement, all seen and on at first. Pressing two hides their entries and keeps every control on screen, nothing in a button is cut off, they are at least 36 px on touch screens, and the next visit remembers the choice",
  differences: "the marking of what differs in a variant is on at first, its button turns it off and on without moving the text, and the choice is kept at the next visit",
  touch24: "touch screens: nothing to press is under 24 px wide or high",
  touch36: "touch screens: nothing to press is under 36 px wide or high (advice only)",
};
// A miss is a line in the report. It makes the run fail only on the screens named here.
// Whoever repairs a test adds its screens, or "all". touch36 stays advice.
const enforced = { selected: ["all"], names: ["all"], namesRight: ["all"], overlap: ["all"], columns: ["all"], news: ["all"], mapTouch: ["all"], strip: ["all"], oneTap: ["all"],
  inSight: ["all"], key: ["all"], mapTop: ["all"], newsKeeps: ["all"], newsRemembered: ["all"], newsAddress: ["all"], links36: ["all"],
  panel: ["all"], lean: ["all"], parts: ["all"], barBound: ["all"], repository: ["all"], classes: ["all"], classFilter: ["all"], differences: ["all"] };
const screens = [
  ...[360, 414, 768].map((width) => ({ name: String(width), width, touch: true })),
  ...[1024, 1280, 1440, 1920, 3440].map((width) => ({ name: String(width), width })),
  { name: "1440-zoom150", width: 1440, zoom: 150 },
];
const views = { strength: "", literature: "#literature/LT/bounds/down/plg/-/dra/all/all", implications: "#implications/e/from/down/plg/-/dra",
  catalogue: "#implications/v/catalogue", origins: "#origins/F/history", list: "#list/F" };
// What opens over or beside the map, looked at on touch screens only.
const extras = {
  "group list": ["dialog[open]", `document.querySelector(".groupHead").click()`],
  "news": ["#news", `if (document.querySelector("#news").hidden) document.querySelector("#toggleNews").click()`],
};

// The functions below run in the page. A point counts as seen when the element there is the one asked for, so
// anything hidden, scrolled away, cut off by a frame or covered by something else is not seen.
const looking = `
  const all = (s) => [...document.querySelectorAll(s)], wait = (ms) => new Promise((done) => setTimeout(done, ms));
  const at = (e, x, y) => { const hit = document.elementFromPoint(x, y); return !!hit && (e === hit || e.contains(hit)); };
  const seen = (e, r) => r.width > 0 && r.height > 0 && [r.left + 1, (r.left + r.right) / 2, r.right - 1].every((x) => [r.top + 2, r.bottom - 2].every((y) => at(e, x, y)));
  const lines = (e) => { const range = document.createRange(); range.selectNodeContents(e); return [...range.getClientRects()]; };
  const complete = (e) => e.scrollWidth <= e.clientWidth + 1 && lines(e).length > 0 && lines(e).every((r) => seen(e.closest("button, a") ?? e, r));
  const label = (e) => { const r = e.getBoundingClientRect(), y = (r.top + r.bottom) / 2; return r.width > 0 && [r.left + 2, r.right - 2].every((x) => x >= 0 && x < innerWidth && at(e, x, y)); };
  const look = () => {
    const names = all(".rowname"), cells = names.map((e) => ({ name: e.textContent, top: Math.min(...lines(e).map((r) => r.top)), bottom: Math.max(...lines(e).map((r) => r.bottom)),
      left: e.getBoundingClientRect().left, right: e.getBoundingClientRect().right }));
    const overlaps = [];
    cells.forEach((a, i) => cells.slice(i + 1).forEach((b) => {
      if (Math.min(a.bottom, b.bottom) - Math.max(a.top, b.top) > 1 && Math.min(a.right, b.right) - Math.max(a.left, b.left) > 1) overlaps.push(a.name + " / " + b.name);
    }));
    return { names: names.filter(complete).map((e) => e.textContent), rows: names.length, overlaps, labels: all(".head").filter(label).length, selected: all(".head.active").some(label),
      columns: new Set(all(".head").filter(label).map((e) => Math.round(e.getBoundingClientRect().left))).size };
  };
  // What is wrong with the button of the news while the news is closed. Everything under it, point by point, is a frame or the page.
  const newsTab = () => {
    const tab = document.querySelector("#toggleNews"), r = tab.getBoundingClientRect(), under = new Set();
    for (let x = r.left + 2; x < r.right; x += 7) for (let y = r.top + 2; y < r.bottom; y += 7) {
      for (const e of document.elementsFromPoint(x, y)) if (!tab.contains(e) && !e.contains(tab) && !e.matches("main")) under.add(e.id || e.className || e.tagName);
    }
    const miss = under.size ? ["over " + [...under].join(", ")] : [], zoom = globalThis.pageZoom?.() ?? 1;
    if (!document.querySelector("#news").hidden) miss.push("the news is open");
    if (r.left < 0 || r.top < 0 || r.right > document.documentElement.clientWidth + 1 || r.bottom > innerHeight || !at(tab, (r.left + r.right) / 2, (r.top + r.bottom) / 2)) miss.push("not on screen");
    const wide = document.body.clientWidth > 1030, fine = matchMedia("(pointer: fine)").matches, size = [r.width, r.height].map((n) => n / zoom + .5);
    if (wide ? size[0] < 32 || size[1] < 96 : fine ? size[1] < 24 : Math.min(...size) < 44) miss.push("too small");
    if (tab.scrollWidth > tab.clientWidth + 1 || tab.scrollHeight > tab.clientHeight + 1) miss.push("its word is cut off");
    return miss;
  };`;
// Things to press: controls, and whatever shows a hand. Links inside a sentence are left out, and parts of a control count as the control.
const targets = (part) => `
  const hand = (e) => getComputedStyle(e).cursor === "pointer", control = "button, a[href], select, input, summary, [role=button]";
  const shown = document.querySelector(${JSON.stringify(part)}), small = {};
  let count = 0;
  for (const e of shown.querySelectorAll("*")) {
    if (!(e.matches(control) || (hand(e) && !hand(e.parentElement) && !e.parentElement.closest(control)))) continue;
    const r = e.getBoundingClientRect(), css = getComputedStyle(e);
    if (!r.width || !r.height || css.visibility === "hidden" || e.disabled) continue;
    if (e.matches("a") && css.display === "inline" && e.parentElement.matches("p, li, td, small")) continue;
    count++;
    const size = Math.min(r.width, r.height);
    if (size >= 35.5) continue;
    const kind = e.tagName.toLowerCase() + (e.id ? "#" + e.id : e.classList.length ? "." + [...e.classList].filter((c) => !/^(active|lit-|has)/.test(c)).join(".") : "");
    const entry = small[kind] ??= { kind, under24: 0, under36: 0, size: Infinity };
    entry[size < 23.5 ? "under24" : "under36"]++;
    if (size < entry.size) Object.assign(entry, { size, box: Math.round(r.width) + " x " + Math.round(r.height), text: (e.getAttribute("aria-label") || e.textContent).replace(/\\s+/g, " ").trim().slice(0, 30) });
  }
  return { count, small: Object.values(small).sort((a, b) => a.size - b.size) };`;

const results = [];
function result(screen, view, test, good, text) {
  const must = !!enforced[test] && (enforced[test].includes("all") || enforced[test].includes(screen.name));
  results.push({ screen: screen.name, view, test, good: !!good, must, text: good ? "" : text });
  if (!good && must) report("check", `${screen.name} px, ${view}: not true that ${tests[test]}: ${text}`);
}
async function touchTargets(screen, view, part = "body") {
  const low = await evaluate(`return [...document.querySelectorAll(${JSON.stringify(part)} + " :is(.newsRead, .pill, .small, .jump, .memberId, .boundAt)")]
    .filter((e) => { const r = e.getBoundingClientRect(); return r.height && r.height < 35.5 && e.matches("a, button"); }).map((e) => e.textContent)`);
  result(screen, view, "links36", !low.length, `${low.length} too low: ${low.slice(0, 4).join("; ")}`);
  const { count, small } = await evaluate(targets(part));
  for (const [test, field] of [["touch24", "under24"], ["touch36", "under36"]]) {
    const some = small.filter((e) => e[field]), total = some.reduce((n, e) => n + e[field], 0);
    result(screen, view, test, !total, `${total} of ${count}: ` + some.map((e) => `${e[field]} ${e.kind} (smallest ${e.box}${e.text ? `, "${e.text}"` : ""})`).join("; "));
  }
}
// Press the map where a finger would: on the part of each thing that is on screen and not covered.
async function stripTest(screen) {
  const miss = [];
  const tap = async (find) => {
    const spot = await evaluate(looking + `
      for (const e of all(${JSON.stringify(find)})) {
        const r = e.getBoundingClientRect(), x = (r.left + r.right) / 2;
        // Not right below the strip: with a longer text it would cover what was pressed, and the map would move.
        const from = e.closest("#chart") ? document.querySelector("#strip").getBoundingClientRect().bottom + 70 : 0;
        for (let y = Math.max(r.top + 8, from); y < Math.min(r.bottom, innerHeight); y += 12) if (at(e, x, y)) return { x, y };
      }`);
    if (!spot) return miss.push("nothing to press: " + find);
    if (screen.touch) {
      await send("Input.dispatchTouchEvent", { type: "touchStart", touchPoints: [spot] });
      await send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
    } else {
      for (const type of ["mousePressed", "mouseReleased"]) await send("Input.dispatchMouseEvent", { type, ...spot, button: "left", clickCount: 1 });
    }
    await sleep(200);
  };
  const now = () => evaluate(looking + `const box = document.querySelector("#strip").getBoundingClientRect();
    return { id: location.hash.split("/")[1], page: Math.round(scrollY), row: Math.round(all(".row")[20].getBoundingClientRect().top), left: document.querySelector("#chart").scrollLeft,
      strip: document.querySelector("#strip strong").textContent, heading: document.querySelector("#detail h2").textContent, shown: box.height > 0 && box.top >= 0 && box.bottom <= innerHeight,
      focus: document.activeElement.id || document.activeElement.className, panel: Math.round(document.querySelector("#detail").getBoundingClientRect().top),
      end: scrollY + innerHeight >= document.documentElement.scrollHeight - 2, height: Math.round(box.height) }`);
  // A little way down, so that a jump to either end shows.
  await evaluate(`document.querySelector("#chart").scrollTop = 260; await new Promise((done) => setTimeout(done, 100));`);
  for (const [what, ...presses] of [["entry", ".head:not(.active, .groupHead)"], ["row", ".row:not(.active)"], ["bar", ".interval:not(.active):not(:has(.groupHead)) .track"],
    ["box", ".interval:not(.active) .groupHead", ".groupEntry"]]) {
    // Boxes may be off to the right or further down.
    if (what === "box") {
      await evaluate(`const chart = document.querySelector("#chart"), a = chart.getBoundingClientRect(), b = document.querySelector(${JSON.stringify(presses[0])}).getBoundingClientRect();
        chart.scrollBy(b.right - a.right + 20, b.top - a.top - a.height / 2); await new Promise((done) => setTimeout(done, 100));`);
    }
    // An entry that is partly hidden moves into view when it is pressed. Here it is whole, so the map has to stay.
    await evaluate(`const chart = document.querySelector("#chart"), a = chart.getBoundingClientRect(), left = document.querySelector(".axis").getBoundingClientRect().right;
      for (const e of document.querySelectorAll(${JSON.stringify(presses[0])})) {
        const r = e.getBoundingClientRect(), box = (e.closest(".interval") ?? e).getBoundingClientRect();
        if (r.bottom < a.top + 70 || r.top > Math.min(a.bottom, innerHeight) - 20 || box.right < left + 20 || box.left > a.right - 20) continue;
        if (e.closest(".interval")) chart.scrollLeft += box.left < left ? box.left - left : Math.max(0, box.right - a.right + 1);
        break;
      }
      await new Promise((done) => setTimeout(done, 100));`);
    const before = await now();
    for (const press of presses) await tap(press);
    const after = await now();
    if (after.id === before.id) miss.push(what + ": nothing was selected");
    if (!after.shown || !after.strip.includes(after.heading)) miss.push(`${what}: the strip says "${after.strip}"`);
    if (Math.abs(after.page - before.page) > 1 || Math.abs(after.row - before.row) > 1 || Math.abs(after.left - before.left) > 1) {
      miss.push(`${what}: moved, page ${before.page} to ${after.page}, row ${before.row} to ${after.row}, left ${before.left} to ${after.left}`);
    }
    await picture(`w${screen.name}-strip-${what}`);
  }
  const enter = async (find) => {
    await evaluate(`document.querySelector(${JSON.stringify(find)}).focus({ preventScroll: true })`);
    for (const type of ["keyDown", "keyUp"]) await send("Input.dispatchKeyEvent", { type, key: "Enter", code: "Enter", windowsVirtualKeyCode: 13, ...(type === "keyDown" ? { text: "\r" } : {}) });
    await sleep(200);
    return await now();
  };
  const row = await enter(".row:not(.active)");
  if (!row.focus.includes("row active")) miss.push("after Enter on a row the focus is on " + row.focus);
  await evaluate(`location.hash = "#map/F/bounds/down/plg/-/dra/all"; await new Promise((done) => setTimeout(done, 200));`);
  await tap("#stripDetails");
  const panel = await now();
  if (panel.focus !== "detail" || (Math.abs(panel.panel) > 2 && !panel.end)) miss.push(`the button of the strip: focus on ${panel.focus}, panel at ${panel.panel}`);
  await picture(`w${screen.name}-strip-details`);
  const linked = await enter("#detail .boundAt");
  if (linked.id === "F" || linked.focus !== "detail" || (Math.abs(linked.panel) > 2 && !linked.end)) miss.push(`link in the panel: focus on ${linked.focus}, panel at ${linked.panel}`);
  await tap("#detail .return");
  const back = await now();
  if (!back.shown || back.focus !== "stripDetails") miss.push("the way back does not show the strip");
  return miss;
}
// From a first visit to the definition with one tap, at the left end of the strip and on its button.
async function oneTapTest(visit) {
  const miss = [];
  for (const code of ["FC", "fc", "LP+", "3Q", "GW", "RW", "IM"]) {
    for (const part of ["#stripText strong", "#stripDetails"]) {
      await visit("#map/" + code, "one tap");
      const spot = await evaluate(looking + `for (let i = 0; i < 30 && document.querySelector("#detail [aria-busy]"); i++) await wait(100);
        const strip = document.querySelector("#strip"), r = document.querySelector(${JSON.stringify(part)}).getBoundingClientRect(), x = r.left + Math.min(20, r.width / 2), y = r.top + Math.min(9, r.height / 2);
        return at(strip, x, y) && document.querySelector("#strip strong").textContent.startsWith(${JSON.stringify(code.toUpperCase())} + " ") ? { x, y } : null;`);
      if (!spot) {
        miss.push(code + ": the strip is not on screen or names another entry");
        continue;
      }
      await send("Input.dispatchTouchEvent", { type: "touchStart", touchPoints: [spot] });
      await send("Input.dispatchTouchEvent", { type: "touchEnd", touchPoints: [] });
      await sleep(250);
      const there = await evaluate(looking + `const h = document.querySelector("#detail .definitionPart h3"), text = document.querySelector("#detail .definitionPart .statementText").getBoundingClientRect();
        return { heading: h.textContent, seen: seen(h, h.getBoundingClientRect()), text: Math.round(text.top), high: innerHeight };`);
      if (there.heading !== "Definition" || !there.seen || there.text > there.high - 100) miss.push(code + ", " + part + ": " + JSON.stringify(there));
    }
    if (code === "FC") await picture("w" + (await evaluate("return innerWidth")) + "-one-tap");
  }
  return miss;
}
// With a mouse in a narrow window: a drag over the words of the strip selects them and the page stays.
async function dragTest() {
  await open("#map/FC");
  const from = await evaluate(`const r = document.querySelector("#stripText strong").getBoundingClientRect(); return { x: r.left + 2, y: r.top + 8, page: scrollY };`);
  const to = { x: from.x + 60, y: from.y }, mouse = (type, { x, y }, buttons) => send("Input.dispatchMouseEvent", { type, x, y, button: "left", buttons, clickCount: 1 });
  await mouse("mousePressed", from, 1);
  await mouse("mouseMoved", to, 1);
  await mouse("mouseReleased", to, 0);
  await sleep(200);
  return await evaluate(`return { text: String(getSelection()), moved: scrollY - ${from.page} };`);
}
// The selected entry in view, and the key. Each part starts from a first visit.
async function sightTest(screen, view, visit, address) {
  const width = screen.width / (screen.zoom ?? 100) * 100, narrow = width <= 1030;
  const helpers = looking + `const $ = (s) => document.querySelector(s);
    const miss = [], visible = (e) => !!e && e.getBoundingClientRect().height > 0;
    const chosen = () => {
      const e = $(".head.active, .row.active"), r = e.getBoundingClientRect(), box = (e.closest(".interval") ?? e).getBoundingClientRect(), chart = $("#chart").getBoundingClientRect();
      const left = e.matches(".head") ? $(".axis").getBoundingClientRect().right : chart.left, strip = $("#strip").getBoundingClientRect();
      if (box.left < left - 1.5 || box.right > chart.right + 1.5) return "beside the map, " + [box.left, box.right, left, chart.right].map(Math.round);
      if (Math.max(r.bottom, box.bottom) < Math.max(chart.top, strip.bottom) || Math.min(r.top, box.top) > Math.min(chart.bottom, innerHeight)) return "above or below the map";
      if (strip.height && !$("#strip strong").textContent.includes($("#detail h2").textContent)) return "the strip says " + $("#strip strong").textContent;
    };`;
  let miss = await evaluate(helpers + `
    for (const id of ["GW", "LT", "FR", "A1", "UNF", "RW"]) {
      for (const how of ["address", "press"]) {
        location.hash = "#map/F/bounds/down/plg/-/dra/all";
        await wait(120);
        const head = all(".head").find((e) => (e.dataset.members ?? e.children[1].textContent).split(" ").includes(id));
        if (how === "press" && head && !head.dataset.members) head.click();
        else if (how === "press" && head) { head.click(); all(".groupEntry").find((e) => e.hash.startsWith("#map/" + id + "/")).click(); }
        else location.hash = "#map/" + id + "/bounds/down/plg/-/dra/all";
        await wait(120);
        if (location.hash.split("/")[1] !== id || !$(".head.active, .row.active")) continue;
        const wrong = chosen();
        if (wrong) miss.push(id + " by " + how + ": " + wrong);
      }
    }
    for (const n of [0, 12, all(".row").length - 1]) {
      const name = all(".rowname")[n].textContent;
      all(".row")[n].click();
      await wait(120);
      const wrong = chosen();
      if (wrong) miss.push(name + ": " + wrong);
    }
    return miss;`);
  result(screen, view, "inSight", !miss.length, miss.join("; "));
  for (const id of ["GW", "LT"]) {
    await evaluate(`location.hash = "#map/F"; await new Promise((done) => setTimeout(done, 150)); location.hash = "#map/${id}"; await new Promise((done) => setTimeout(done, 150));`);
    await picture(`w${screen.name}-chosen-${id}`);
  }

  await visit(address, view);
  miss = await evaluate(helpers + `
    const key = $("#mapKey"), toggle = $("#keyToggle");
    if (visible(key)) miss.push("open at first");
    if (!label(toggle)) miss.push("its button is not seen");
    toggle.click();
    await wait(150);
    const last = all("#mapKey .keyItem, #mapKey p, #mapKey button").filter(visible).sort((a, b) => a.getBoundingClientRect().bottom - b.getBoundingClientRect().bottom).at(-1);
    const more = key.scrollHeight > key.clientHeight + 2, edge = key.getBoundingClientRect().right + 1;
    if (more !== key.classList.contains("more")) miss.push("fading is wrong at the start");
    for (const e of all("#mapKey .keyItem > *, #mapKey p, #mapKey .barEnds > *")) if (visible(e) && (e.getBoundingClientRect().right > edge || e.scrollWidth > e.clientWidth + 1 && e.clientWidth)) miss.push("cut off: " + e.textContent);
    key.scrollTop = key.scrollHeight;
    await wait(150);
    if (key.classList.contains("more")) miss.push("still fading at the end");
    if (last.getBoundingClientRect().bottom > key.getBoundingClientRect().bottom + 1) miss.push("the end is cut off");
    key.scrollTop = 0;
    await wait(150);
    return miss;`);
  await picture(`w${screen.name}-key`);
  const escape = async () => { for (const type of ["keyDown", "keyUp"]) await send("Input.dispatchKeyEvent", { type, key: "Escape", code: "Escape", windowsVirtualKeyCode: 27 }); await sleep(100); };
  await escape();
  if (!await evaluate(`return document.querySelector("#mapKey").hidden && document.activeElement.id === "keyToggle"`)) miss.push("Escape does not close it");
  result(screen, view, "key", !miss.length, miss.join("; "));

  await visit(address, view);
  if (!narrow) {
    miss = await evaluate(helpers + `
      for (const what of ["first press", "second press"]) {
        $("#toggleNews").click();
        await wait(150);
        const wrong = chosen();
        if (wrong) miss.push(what + ": " + wrong);
      }
      $("#toggleNews").click();
      await wait(150);
      return miss;`);
    result(screen, view, "newsKeeps", !miss.length, miss.join("; "));
    await picture(`w${screen.name}-news-column`);

    // Opened by hand just now. Then: the next visit, closed by Escape, the next visit, and a first visit with what the old version kept.
    miss = [];
    const shows = async (wanted, what) => { if (await evaluate(`return !document.querySelector("#news").hidden`) !== wanted) miss.push(what); };
    await open(address);
    await shows(true, "opened, and closed at the next visit");
    if (await evaluate(looking + `const tab = document.querySelector("#toggleNews"); return !label(tab) || tab.getAttribute("aria-expanded") !== "true"`)) miss.push("no button to close it");
    await escape();
    if (await evaluate(`return document.activeElement.id !== "toggleNews"`)) miss.push("the focus is not on the button after Escape");
    await open(address);
    await shows(false, "closed, and open at the next visit");
    await evaluate(`localStorage.removeItem("cardinals:newsTab"); localStorage.setItem("cardinals:news", "open")`);
    await open(address);
    await shows(false, "open because of the old key");
    if (await evaluate(`return localStorage.getItem("cardinals:news") !== null`)) miss.push("the old key is still there");
    where = `${view} at ${screen.name}`;
    result(screen, view, "newsRemembered", !miss.length, miss.join("; "));
  }

  // The address of an item, as a first visit and inside the page.
  const slug = slugs[11];
  miss = [];
  for (const way of ["first visit", "inside the page"]) {
    await visit("", view);
    await evaluate(`localStorage.setItem("cardinals:newsTab", "closed")`);
    if (way === "first visit") await open("#news/" + slug);
    else await evaluate(`location.hash = "#news/${slug}"; await new Promise((done) => setTimeout(done, 200));`);
    const wrong = await evaluate(looking + `const title = all(".newsTitle").find((a) => a.hash === "#news/${slug}"), miss = [];
      if (!title || !label(title)) miss.push("the title is not on screen");
      else if (title.closest("article").getBoundingClientRect().top > innerHeight / 2) miss.push("the item is far down");
      if (document.activeElement !== title) miss.push("the focus is on " + (document.activeElement.id || document.activeElement.className));
      if (localStorage.getItem("cardinals:newsTab") !== "closed") miss.push("what is remembered has changed");
      if (!all(".plot").length) miss.push("the map is gone");
      return miss;`);
    if (way === "first visit") await picture(`w${screen.name}-news-item`);
    await escape();
    if (!await evaluate(`return document.querySelector("#news").hidden && document.activeElement.id === "toggleNews" && location.hash.startsWith("#map/")`)) wrong.push("Escape does not lead back to the page");
    miss.push(...wrong.map((text) => way + ": " + text));
  }
  where = `${view} at ${screen.name}`;
  result(screen, view, "newsAddress", !miss.length, miss.join("; "));
}
// The panel of a principle: short and long ones, one with a wide formula, from the literature, one without a statement, two whose text marks what differs, and two with work in Lean that is no bound.
const panelEntries = ["F", "GW", "LP+", "FC", "FR", "LT", "RW", "CD", "P", "ETW"];
const panelLook = looking + `
  const panelMiss = (id, whole) => {
    const miss = [], panel = document.querySelector("#detail"), one = (s) => panel.querySelector(s), box = (e) => e.getBoundingClientRect(), name = (e) => e.className || e.tagName;
    if (one(".principleBody")?.hasAttribute("aria-busy") !== false) return [id + ": not loaded"];
    const blocks = [...one(".principleHead").children, ...one(".principleBody").children], inner = [...panel.querySelectorAll(".principlePart > *, .boundGroup > *, .principleFolds > *")];
    const edge = Math.round(box(blocks[0]).left);
    for (const e of [...blocks, ...inner]) if (Math.abs(box(e).left - edge) > 1) miss.push("another left edge: " + name(e));
    blocks.forEach((e, i) => { if (i && box(e).top < box(blocks[i - 1]).bottom - 1) miss.push("beside the one before: " + name(e)); });
    const heads = [...panel.querySelectorAll("h2, h3, h4")], level = (e) => +e.tagName[1];
    if (level(heads[0]) !== 2 || heads.filter((e) => level(e) === 2).length !== 1 || heads.some((e, i) => i && level(e) > level(heads[i - 1]) + 1)) miss.push("order of headings");
    const shown = heads.filter((e) => level(e) === 3).map((e) => e.textContent).join(), wanted = ["Definition,Strength bounds,Lean", "Definition,Strength bounds,Lean,Related principles"];
    if (!wanted.includes(shown)) miss.push("sections: " + shown);
    for (const e of panel.querySelectorAll("details")) e.open = true;
    const inside = (e) => { const css = getComputedStyle(e); return box(e).right - parseFloat(css.paddingRight); };
    for (const m of panel.querySelectorAll("math")) {
      const frame = m.closest(".formula");
      if (frame && ["auto", "scroll"].includes(getComputedStyle(frame).overflowX)) {
        if (frame.scrollHeight > frame.clientHeight + 1) miss.push("a formula is cut off below");
        if (box(frame).right > inside(panel) + 1) miss.push("the frame of a formula is too wide");
        if (whole && frame.scrollWidth > frame.clientWidth + 1) miss.push("a formula has to be scrolled by " + (frame.scrollWidth - frame.clientWidth) + " px: " + m.textContent.slice(0, 20));
      } else if (box(m).right > inside(one(".principle")) + 1) miss.push("a formula is too wide: " + m.textContent.slice(0, 20));
    }
    if (panel.scrollWidth > panel.clientWidth + 1) miss.push("the panel scrolls sideways");
    if (document.documentElement.scrollWidth > document.documentElement.clientWidth) miss.push("the page scrolls sideways");
    return miss.map((text) => id + ": " + text);
  };
  const entry = async (id, tab = "-") => {
    location.hash = "#map/" + id + "/" + tab + "/down/plg/-/dra/all";
    for (let i = 0; i < 40; i++) { await wait(100); if (document.querySelector("#detail .code")?.textContent === id && !document.querySelector("#detail [aria-busy]")) break; }
  };`;
async function entryPicture(id, name) {
  await evaluate(panelLook + `await entry(${JSON.stringify(id)}); document.querySelector("#detail .leanPart").scrollIntoView({ block: "start" }); await wait(100);`);
  await picture(name);
}
async function panelTest(screen, view, visit) {
  // Every principle on a narrow screen and on two wide ones, a few of them on the others.
  const list = ![360, 1280, 1440].includes(screen.width) || screen.zoom ? JSON.stringify(panelEntries) : `(await import(${JSON.stringify(base + "data/catalog.js")})).principles.map((p) => p.id)`;
  const wide = screen.width / (screen.zoom ?? 100) * 100 > 1030, every = `for (const id of ${list}) { await entry(id); miss.push(...panelMiss(id, whole)); }`;
  await visit("", view);
  let miss = await evaluate(panelLook + `const miss = [], whole = true; ${every} return miss;`);
  if (screen.width === 1280) {
    const press = `document.querySelector("#toggleNews").click(); await wait(200);`;
    const more = await evaluate(panelLook + `const miss = [], whole = true; ${press} if (document.querySelector("#news").hidden) return ["the news is closed"]; ${every} ${press} return miss;`);
    miss.push(...more.map((text) => "beside the news, " + text));
  }
  if (wide) {
    for (const [key, size] of [["ArrowLeft", "largest"], ["ArrowRight", "smallest"]]) {
      const more = await evaluate(panelLook + `const miss = [], whole = false, handle = [...document.querySelectorAll("main > .splitter")].find((e) => !e.hidden && e.nextElementSibling?.id === "detail");
        if (!handle) return ["no divider"];
        handle.focus();
        for (let i = 0; i < 90; i++) handle.dispatchEvent(new KeyboardEvent("keydown", { key: "${key}", bubbles: true }));
        ${every} return miss;`);
      miss.push(...more.map((text) => size + " panel, " + text));
      await picture(`w${screen.name}-panel-${size}`);
    }
  }
  result(screen, view, "panel", !miss.length, miss.slice(0, 8).join("; "));

  // From the line under the name to the part on Lean.
  await visit("#map/GW/-/down/plg/-/dra/all", view);
  miss = await evaluate(panelLook + `const miss = [], box = (e) => e.getBoundingClientRect(), panel = document.querySelector("#detail"), zoom = globalThis.pageZoom?.() ?? 1;
    for (const id of ["GW", "RW", "LP+"]) {
      await entry(id);
      const line = panel.querySelector(".toLean"), part = panel.querySelector(".leanPart");
      if (!line || !part) { miss.push(id + ": missing"); continue; }
      line.click();
      await wait(150);
      const y = box(part).top - (${wide} ? box(panel).top : 0), end = ${wide} ? panel.scrollTop + panel.clientHeight >= panel.scrollHeight - 2 : scrollY + innerHeight >= document.documentElement.scrollHeight - 2;
      if ((y < -2 || y > 40 * zoom) && !end) miss.push(id + ": the part is at " + Math.round(y));
      for (const e of part.querySelectorAll("details")) e.open = true;
      const names = [...part.querySelectorAll(".leanLine > *")];
      if (names.length < 4) miss.push(id + ": " + names.length + " names");
      for (const e of names) if (box(e).right > box(part).right + 1 || e.scrollWidth > e.clientWidth + 1 && e.clientWidth) miss.push(id + ": cut off: " + e.textContent);
      if (matchMedia("(pointer: coarse)").matches) for (const e of [line, ...part.querySelectorAll(".leanLine a")]) if (box(e).height < 32) miss.push(id + ": too low: " + e.textContent + " " + Math.round(box(e).height));
    }
    scrollTo(0, 0);
    return miss;`);
  await entryPicture("GW", `w${screen.name}-lean`);
  result(screen, view, "lean", !miss.length, miss.slice(0, 8).join("; "));

  // The three parts that older addresses name.
  await visit("#map/FR/bounds/down/plg/-/dra/all", view);
  miss = await evaluate(panelLook + `const miss = [], panel = document.querySelector("#detail"), top = (s) => panel.querySelector(s).getBoundingClientRect().top - panel.getBoundingClientRect().top;
    const near = (s) => { const y = top(s); return y > -2 && y < panel.clientHeight / 2 || panel.scrollTop + panel.clientHeight >= panel.scrollHeight - 2 && y < panel.clientHeight; };
    for (const first of [true, false]) {
      await entry("FR", "bounds");
      if (${wide} ? !near(".strengthPart") : scrollY) miss.push("bounds");
      await entry("FR", "statement");
      if (!panel.querySelector(".definitionPart .statementText") || scrollY) miss.push("statement");
      await entry("FR", "history");
      if (!panel.querySelector("[data-fold=history]").open || (${wide} ? !near("[data-fold=history]") : scrollY)) miss.push("history");
    }
    return [...new Set(miss)];`);
  result(screen, view, "parts", !miss.length, miss.join("; "));

  // Pressing a bar leads to its bound.
  await visit("#map/F/-/down/plg/-/dra/all", view);
  miss = await evaluate(panelLook + `const miss = [], panel = document.querySelector("#detail");
    for (const id of ["RW", "FC", "LT", "F"]) {
      const head = all(".head").find((e) => e.hash?.startsWith("#map/" + id + "/") || e.children[1]?.textContent === id);
      const bar = head?.closest(".interval")?.querySelector(".track:not([aria-haspopup])");
      if (!bar) continue;
      bar.click();
      await wait(700);
      if (location.hash.split("/")[1] !== id) { miss.push(id + ": not selected"); continue; }
      const found = panel.querySelector(".bound.found"), a = panel.getBoundingClientRect();
      if (!${wide}) { if (found || scrollY) miss.push(id + ": the page or the panel moved"); continue; }
      const r = found?.getBoundingClientRect(), kind = [...bar.classList].find((c) => ["lean", "paper", "goal"].includes(c));
      if (!found) miss.push(id + ": no bound is marked");
      else if (found.dataset.kind !== kind) miss.push(id + ": another kind of bound");
      else if (r.top < a.top - 1 || r.top > Math.min(a.bottom, innerHeight) - 30) miss.push(id + ": its bound is not in view");
      document.querySelectorAll(".bound.found").forEach((e) => e.classList.remove("found"));
      globalThis.barsTried = (globalThis.barsTried ?? 0) + 1;
    }
    if (${wide} && !(globalThis.barsTried >= 2)) miss.push("only " + (globalThis.barsTried ?? 0) + " bars were pressed");
    return miss;`);
  result(screen, view, "barBound", !miss.length, miss.join("; "));

  // The form beside the name, in the panel and, on a very wide map, in the labels.
  miss = await evaluate(panelLook + `const miss = [], box = (e) => e.getBoundingClientRect(), zoom = globalThis.pageZoom?.() ?? 1;
    for (const id of ["P", "FR", "RW"]) {
      await entry(id);
      const tag = document.querySelector("#detail .principleHead .classTag"), name = document.querySelector("#detail h2");
      if (!tag || !/^[\u03a0\u03a3\u0394]/.test(tag.textContent)) { miss.push(id + ": no form"); continue; }
      const r = box(tag), h = box(name);
      if (!r.width || r.right > box(document.querySelector("#detail")).right || r.bottom < h.top || r.top > h.bottom + 40 * zoom) miss.push(id + ": its form is not beside the name");
      if (lines(tag).some((l) => Math.abs(l.top - lines(tag)[0].top) > r.height / 2)) miss.push(id + ": its form is broken in two");
    }
    const labels = (when) => { for (const e of all("#chart .head")) {
      const a = box(e), column = box(e.closest(".interval"));
      const inside = [...e.querySelectorAll("*")].map(box).filter((r) => r.width && r.height && (r.left < a.left - 1.5 || r.right > a.right + 1.5));
      if (e.scrollWidth > e.clientWidth + 1 || a.right > column.right + 1.5 || a.left < column.left - 1.5) miss.push("wider than its column" + when + ": " + e.textContent);
    } };
    labels("");
    if (${wide}) {
      document.querySelector("#toggleNews").click();
      await wait(150);
      labels(" beside the news");
      document.querySelector("#toggleNews").click();
      localStorage.removeItem("cardinals:newsTab");
    }
    return miss;`);
  result(screen, view, "classes", !miss.length, miss.slice(0, 8).join("; "));
  if (screen.width >= 1920) {
    await evaluate(`document.querySelector("#chart").scrollLeft = 500; await new Promise((done) => setTimeout(done, 150));`);
    await picture(`w${screen.name}-labels`);
  }

  // The filter by the form of the statement. On a phone it is behind the button of the key, which then names what is shown.
  await visit("", view);
  const filterMiss = (first) => evaluate(looking + `const miss = [], $ = (s) => document.querySelector(s), classes = () => all(".classButton"), on = (b) => b.getAttribute("aria-pressed") === "true";
    const phone = !$("#layers").offsetHeight, zoom = globalThis.pageZoom?.() ?? 1, touch = matchMedia("(pointer: coarse)").matches;
    if (phone) { if (!${first} && !all("#chosenFilters .chosenClass").length) miss.push("the closed filters do not say what is shown"); $("#keyToggle").click(); await wait(100); }
    const seenAll = (when) => {
      for (const b of all("#layers button, #layers select, .bar > .tools > *")) {
        const r = b.getBoundingClientRect();
        if (r.left < 0 || r.right > $(".bar").getBoundingClientRect().right + 1 || !label(b)) miss.push(when + ", not seen: " + b.textContent);
        if (b.matches(".classes *") && (b.scrollWidth > b.clientWidth + 1 || Math.min(r.width, r.height) / zoom + .5 < (touch ? 36 : 24))) miss.push(when + ", cut off or too small: " + b.textContent);
      }
      if (document.documentElement.scrollWidth > document.documentElement.clientWidth) miss.push(when + ", the page is too wide");
    };
    seenAll("at first");
    if (${first}) {
      if (classes().length < 5 || !classes().every(on) || $(".allClasses").getAttribute("aria-disabled") !== "true") miss.push("not all on at first");
      const before = all(".head").length, place = () => ["#keyToggle", "#chart"].map((s) => { const r = $(s).getBoundingClientRect(); return [r.left, r.top].map(Math.round).join(); }).join(" "), old = place();
      for (const i of [0, 2]) { classes()[i].click(); await wait(120); }
      if (all(".head").length >= before) miss.push("nothing is hidden");
      if (place() !== old) miss.push("the controls move: " + old + " to " + place());
      seenAll("two off");
    }
    if (classes().map(on).join() !== classes().map((_, i) => ![0, 2].includes(i)).join() || $(".allClasses").getAttribute("aria-disabled") !== "false") miss.push("the wrong buttons are off");
    return miss;`);
  miss = await filterMiss(true);
  await picture(`w${screen.name}-classes-off`);
  await open("");
  miss.push(...await filterMiss(false));
  where = `${view} at ${screen.name}`;
  result(screen, view, "classFilter", !miss.length, miss.slice(0, 8).join("; "));

  // What differs from the first of the family.
  await visit("#map/P/-/down/plg/-/dra/all", view);
  const marks = (wanted, press) => evaluate(panelLook + `const miss = [], $ = (s) => document.querySelector(s);
    for (let i = 0; i < 40 && $("#detail [aria-busy]") || i < 1; i++) await wait(100);
    const button = $("#detail .differences"), text = $("#detail .statementText"), part = text?.querySelector(".differs");
    if (!button || !part) return ["no button, or nothing that differs"];
    const places = () => [...text.querySelectorAll("p, li, .formula")].map((e) => { const r = e.getBoundingClientRect(); return [r.left, r.width, r.height].map(Math.round).join(); }).join(" ");
    const state = () => [button.getAttribute("aria-pressed") === "true", getComputedStyle(part, "::before").content !== "none"].join();
    if (state() !== "${wanted},${wanted}") miss.push("wanted ${wanted}, and the button and the lines are " + state());
    if (!/Mark differences from /.test(button.textContent) || !button.getBoundingClientRect().height) miss.push("the button says " + button.textContent);
    if (${press}) { const before = places(); button.click(); await wait(100); if (state() !== "${!wanted},${!wanted}") miss.push("pressed, and it is " + state()); if (places() !== before) miss.push("the text moves"); }
    return miss;`);
  miss = await marks(true, true);
  await picture(`w${screen.name}-differences-off`);
  await open("#map/ETW/-/down/plg/-/dra/all");
  miss.push(...await marks(false, true));
  await picture(`w${screen.name}-differences-on`);
  await open("#map/P/-/down/plg/-/dra/all");
  miss.push(...await marks(true, false));
  where = `${view} at ${screen.name}`;
  result(screen, view, "differences", !miss.length, miss.join("; "));
}
// The links to the repository on GitHub, in the build that `base` names now. Returns what is wrong, and the height of the header.
async function repositoryTest(screen, visit) {
  const on = !!(await (await fetch(base + "data/site.json")).json()).leanFiles, miss = [], name = `w${screen.name}-repository-${on ? "on" : "off"}`;
  await visit("#map/F/-/down/plg/-/dra/all", "repository");
  const seen = await evaluate(looking + `const $ = (s) => document.querySelector(s), miss = [], mark = $("#repository"), box = (e) => e.getBoundingClientRect(), on = ${on};
    const toIt = (part) => [...$(part).querySelectorAll("a[href^='https://github.com/tsvibt/']")], zoom = globalThis.pageZoom?.() ?? 1;
    for (let i = 0; i < 30 && $("#detail [aria-busy]"); i++) await wait(100);
    if (on !== !!mark) miss.push("the mark is " + (mark ? "there" : "missing"));
    if (!on && ($(".brand").lastElementChild !== $("h1") || $(".brand").children.length !== 2)) miss.push("something is left beside the title");
    if (on && mark) {
      const r = box(mark), h = box($("h1")), size = Math.min(r.width, r.height) / zoom + .5, img = mark.querySelector("img");
      if (mark.getAttribute("aria-label") !== "GitHub repository" || mark.rel !== "noopener noreferrer" || mark.getAttribute("href") !== "https://github.com/tsvibt/large-cardinals") miss.push("its name or address");
      if (size < (matchMedia("(pointer: coarse)").matches ? 44 : 36)) miss.push("the place to press is " + Math.round(r.width) + " x " + Math.round(r.height));
      if (!img.naturalWidth || Math.abs(img.getBoundingClientRect().width / zoom - 20) > .6) miss.push("the picture");
      if (!label(mark) || r.left < 0 || r.right > document.documentElement.clientWidth) miss.push("it is not on screen");
      if (Math.abs(r.left - h.right) > 24 * zoom || Math.abs((r.top + r.bottom) - (h.top + h.bottom)) > 6 * zoom) miss.push("it is not beside the title");
      for (const e of all("header button, h1")) { const b = box(e); if (b.width && Math.min(r.right, b.right) - Math.max(r.left, b.left) > 1 && Math.min(r.bottom, b.bottom) - Math.max(r.top, b.top) > 1) miss.push("it covers " + (e.id || e.tagName)); }
      if (lines($("h1")).length > 1 || $("h1").scrollWidth > $("h1").clientWidth + 1) miss.push("the title is broken or cut off");
      mark.focus();
      if (document.activeElement !== mark) miss.push("not reached by the keyboard");
      mark.blur();
    }
    for (const e of $("#detail").querySelectorAll("details")) e.open = true;
    const hrefs = toIt("#detail").map((a) => a.href);
    if (on ? !hrefs.some((h) => /\\.lean#L\\d+$/.test(h)) || !hrefs.some((h) => h.endsWith("/blob/main/principles/f.md")) : hrefs.length) miss.push("links in the panel: " + hrefs.length);
    if (document.documentElement.scrollWidth > document.documentElement.clientWidth || $("#detail").scrollWidth > $("#detail").clientWidth + 1) miss.push("wider than the window");
    $("#keyToggle").click();
    await wait(100);
    const inKey = toIt("#mapKey");
    if (inKey.length !== +on || on && inKey[0].getBoundingClientRect().height < 1) miss.push("links in the key: " + inKey.length);
    $("#keyToggle").click();
    $("#help").click();
    if (toIt("#content").length !== +on) miss.push("links in the guide: " + toIt("#content").length);
    $("#close").click();
    return { miss, header: Math.round(box($("header")).height / zoom) };`);
  miss.push(...seen.miss);
  await picture(name);
  await evaluate(`document.querySelector("#detail [data-fold=files]").scrollIntoView({ block: "end" })`);
  await picture(name + "-panel");
  if (on) {
    await evaluate(`document.querySelector("#keyToggle").click(); document.querySelector("#mapKey a").scrollIntoView({ block: "center" })`);
    await picture(name + "-key");
  }
  const { sources } = await (await fetch(base + "data/site.json")).json();
  await visit(sources.rw.page, "repository");
  const note = await evaluate(`const d = document.documentElement; return { links: document.querySelectorAll("a[href^='https://github.com/tsvibt/']").length, foot: document.querySelector(".provenance").textContent, wide: d.scrollWidth - d.clientWidth }`);
  if (on ? note.links < 1 || !note.foot.includes("This text on GitHub") : note.links || !note.foot.includes("In the repository: results/")) miss.push("links of a note: " + note.links);
  if (note.wide > 0) miss.push("a note is wider than the window");
  await evaluate(`document.querySelector("#about-this-text").scrollIntoView({ block: "end" })`);
  await picture(name + "-note");
  return { miss: miss.map((text) => (on ? "on: " : "off: ") + text), header: seen.header, on };
}
for (const screen of screens) {
  await send("Emulation.setDeviceMetricsOverride", { width: screen.width, height: 900, deviceScaleFactor: 1, mobile: !!screen.touch });
  await send("Emulation.setTouchEmulationEnabled", { enabled: !!screen.touch, maxTouchPoints: 5 });
  const origin = () => new URL(base).origin;
  const visit = async (address, name) => {
    await send("Page.navigate", { url: "about:blank" });
    await send("Storage.clearDataForOrigin", { origin: origin(), storageTypes: "local_storage" });
    await open(address);
    if (screen.zoom) {
      await evaluate(`localStorage.setItem("cardinals:zoom:" + location.pathname.replace(/index\\.html$/, ""), "${screen.zoom}")`);
      await open(address);
      expect(await evaluate(`return pageZoom() === ${screen.zoom / 100}`), "page zoom was not remembered");
    }
    where = `${name} at ${screen.name}`;
  };
  const width = async (view) => {
    const over = await evaluate(`const d = document.documentElement; return Math.max(d.scrollWidth, document.body.scrollWidth) - Math.min(d.clientWidth, ${screen.width})`);
    result(screen, view, "page", over <= 0, `wider by ${over} px`);
  };
  for (const [view, address] of Object.entries(views)) {
    await visit(address, view);
    if (screen.touch) expect(await evaluate(`return matchMedia("(pointer: coarse) and (hover: none)").matches && innerWidth >= ${screen.width}`), "touch emulation is off");
    await width(view);
    await picture(`w${screen.name}-${view}`);
    const tab = await evaluate(looking + "return newsTab();");
    result(screen, view, "news", !tab.length, tab.join("; "));
    if (view === "strength") {
      const begin = await evaluate(looking + "return look();");
      const right = await evaluate(looking + `let frame = document.querySelector(".head");
        while (frame && !(frame.scrollWidth > frame.clientWidth + 1 && /auto|scroll/.test(getComputedStyle(frame).overflowX))) frame = frame.parentElement;
        if (frame) frame.scrollLeft = frame.scrollWidth;
        await wait(150);
        return { ...look(), moved: Math.round(frame?.scrollLeft ?? 0) };`);
      const count = (s) => `${s.names.length} complete names of ${s.rows}`;
      result(screen, view, "selected", begin.selected, "the selected entry is hidden, cut off or covered");
      result(screen, view, "names", begin.names.length, count(begin));
      if (screen.width >= 1440 && !screen.zoom) result(screen, view, "columns", begin.columns >= 9, begin.columns + " columns");
      const high = await evaluate(looking + `await wait(50); const $ = (s) => document.querySelector(s), miss = [], zoom = globalThis.pageZoom?.() ?? 1, width = document.body.clientWidth;
        const parts = [...all("#layers > .scope, #layers :is(.evidence, .classes) > *"), ...all(".bar > :not(#layers, .tools)"), ...all(".bar > .tools > *")].filter((e) => e.offsetHeight);
        const middles = [...new Set(parts.map((e) => { const r = e.getBoundingClientRect(); return Math.round((r.top + r.bottom) / 2 / zoom / 8); }))].sort((a, b) => a - b);
        const rows = middles.filter((m, i) => !i || m - middles[i - 1] > 1).length, deep = Math.round($("#intro p").getBoundingClientRect().height / zoom / parseFloat(getComputedStyle($("#intro p")).lineHeight));
        if (rows > (width > 1030 ? 1 : 2)) miss.push(rows + " rows of controls");
        if (deep > (width > 600 ? 1 : 2)) miss.push(deep + " lines under the header");
        const top = $("#chart").getBoundingClientRect().top;
        if (innerWidth === 1440 && zoom === 1 && top > 130) miss.push("the map starts at " + top);
        if (Math.abs($("#chart").getBoundingClientRect().bottom - $("#workspace").getBoundingClientRect().bottom) > 2) miss.push("something below the map");
        return miss;`);
      result(screen, view, "mapTop", !high.length, high.join("; "));
      result(screen, view, "namesRight", right.names.length && right.labels, `${count(right)}, ${right.labels} entry labels, after ${right.moved} px`);
      const overlaps = [...new Set([...begin.overlaps, ...right.overlaps])];
      result(screen, view, "overlap", begin.rows && !overlaps.length, begin.rows ? `${overlaps.length} pairs: ${overlaps.slice(0, 4).join("; ")}` : "no names found");
      if (right.moved) await picture(`w${screen.name}-${view}-right`);
    }
    if (screen.touch && view === "strength") {
      const tight = await evaluate(`return [...document.querySelectorAll("#chart :is(.row, .foldone, .head)")].filter((e) => {
        const r = e.getBoundingClientRect(); return Math.min(r.width, r.height) < 35.5; }).map((e) => e.textContent)`);
      result(screen, view, "mapTouch", !tight.length, `${tight.length} too small: ${tight.slice(0, 4).join("; ")}`);
    }
    if (screen.touch) await touchTargets(screen, view);
    if (view === "strength") {
      const hidden = await evaluate(`return !document.querySelector("#strip").offsetHeight`);
      const narrow = screen.width / (screen.zoom ?? 100) * 100 <= 1030;
      if (narrow && !hidden) await visit(address, view);
      const miss = narrow ? (hidden ? ["no strip"] : await stripTest(screen)) : hidden ? [] : ["a strip"];
      result(screen, view, "strip", !miss.length, miss.join("; "));
      await visit(address, view);
      await sightTest(screen, view, visit, address);
      await panelTest(screen, view, visit);
    }
  }
  if (screen.touch) {
    for (const [name, [part, code]] of Object.entries(extras)) {
      await visit("", name);
      await evaluate(code);
      await sleep(150);
      await width(name);
      await touchTargets(screen, name, part);
      await picture(`w${screen.name}-${name.replace(" ", "-")}`);
    }
  }
  const states = [];
  for (const address of [main, second]) {
    base = address;
    states.push(await repositoryTest(screen, visit));
  }
  base = main;
  const wrong = states.flatMap((s) => s.miss);
  if (states[0].on === states[1].on) wrong.push("both builds have the same state of the switch");
  if (states[0].header !== states[1].header) wrong.push(`the header is ${states[0].header} and ${states[1].header} px high`);
  where = "repository at " + screen.name;
  result(screen, "repository", "repository", !wrong.length, wrong.join("; "));
  if (![414, 1440].includes(screen.width)) {
    for (const slug of pages) {
      await visit(`review/${slug}.html`, "reading page " + slug);
      await width("reading page " + slug);
    }
  }
}
// A narrow window with a mouse, and phones of the common widths with a usual height.
await send("Emulation.setTouchEmulationEnabled", { enabled: false });
await send("Emulation.setDeviceMetricsOverride", { width: 800, height: 900, deviceScaleFactor: 1, mobile: false });
const dragged = await dragTest();
where = "drag over the strip";
expect(dragged.text.length > 2 && dragged.moved === 0, "a drag over the strip does not select its text: " + JSON.stringify(dragged));
await send("Emulation.setTouchEmulationEnabled", { enabled: true, maxTouchPoints: 5 });
for (const width of [360, 390, 414]) {
  await send("Emulation.setDeviceMetricsOverride", { width, height: 780, deviceScaleFactor: 1, mobile: true });
  const miss = await oneTapTest(async (address, name) => {
    await open(address);
    where = `${name} at ${width}`;
  });
  await open("#map/FC");
  await picture(`w${width}-first-visit`);
  result({ name: String(width) }, "strength", "oneTap", !miss.length, miss.join("; "));
}
socket.close();
console.log(JSON.stringify({ problems, loads, addresses: visited.count, requests: [...new Set([...requests].map((r) => r.replace(main, "").replace(second, "")))].sort(), keys: keys.sort(), pictures, tests, results }));
