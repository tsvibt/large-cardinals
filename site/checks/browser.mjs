// Open the built site in Chrome, visit every view and entry, and report every error, blocked load and outside request.
// Started by run.py, which starts Chrome with a throwaway profile:
//     deno run ... site/checks/browser.mjs URL DEBUGGING_ADDRESS SCREENSHOT_FOLDER
// Prints one JSON object. Built-in functions only. Written by Claude (claude-opus-5-6), 31 December 2026.
const [base, debugging, shots] = Deno.args;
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
let serial = 0, where = "start";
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
  for (const p of catalog.principles) list.push(["origins", p.id, "history", "down/plg/-/dra"]);
  for (const scope of ["all", "project", "literature", "review"]) for (const way of ["up", "down"]) for (const open of ["-", "all"])
    for (const kinds of ["p", "l", "g", "pl", "plg"]) list.push(["map", "F", "bounds", [way, kinds, open, "dra", scope].join("/")]);
  const empty = [];
  for (const parts of list) {
    location.hash = "#" + parts.join("/");
    await new Promise((done) => setTimeout(done, 110)); // Chrome drops address changes faster than 200 in 10 seconds
    if (location.hash !== "#" + parts.join("/")) empty.push("not reached: " + parts.join("/"));
    if (!document.querySelector("#chart").children.length || !document.querySelector("#detail").children.length) empty.push(location.hash);
  }
  return { count: list.length, empty };`);
expect(!visited.empty.length, "empty views " + visited.empty.slice(0, 5));

// The things a visitor presses.
where = "dialogs and controls";
await open("#map/F/bounds/down/plg/-/dra/all");
where = "dialogs and controls";
const press = (code) => evaluate(`const $ = (s) => document.querySelector(s), all = (s) => [...document.querySelectorAll(s)], wait = (ms) => new Promise((done) => setTimeout(done, ms)); ${code}`);
expect(await press(`$("#help").click(); return $("#dialog").open && $("#content").textContent.length > 500`), "guide");
await picture("guide");
expect(await press(`$("#close").click(); $("#find").click(); const i = $("#content input"); i.value = "woodin"; i.dispatchEvent(new Event("input")); return all("#content .jump").length > 1`), "search");
await picture("search");
expect(await press(`$("#close").click(); $("#detail .sources button").click(); await wait(300); return $("#dialog").open && $("#content").textContent.length > 20 && !$("#content").textContent.includes("Loading")`), "source dialog");
await picture("source");
expect(await press(`$("#close").click(); all(".edge")[0].dispatchEvent(new MouseEvent("click", { bubbles: true })); return $("#dialog").open && !!$("#content .proofStep")`), "arrow dialog");
await picture("arrow");
expect(await press(`$("#close").click(); all(".groupHead")[0].click(); return all("#content .groupEntry").length > 1`), "group dialog");
await picture("group");
expect(await press(`$("#close").click(); const n = all(".row").length; $("#fold").click(); await wait(50); const m = all(".row").length; $("#fold").click(); await wait(50); return m > n && all(".row").length === n`), "expand and collapse");
expect(await press(`$("#flip").click(); await wait(50); return !!$(".plot.reversed")`), "order");
expect(await press(`for (const b of all("#newsFilters button")) { b.click(); await wait(20); } all("#newsFilters button")[0].click(); return all("#newsList .finding").length > 10`), "news filters");
expect(await press(`$("#toggleNews").click(); const hidden = $("#news").hidden; $("#toggleNews").click(); return hidden && !$("#news").hidden`), "news panel");
expect(await press(`const g = $(".splitter"); g.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowRight", bubbles: true })); return !!$("main").style.gridTemplateColumns`), "panel divider");
expect(await press(`const key = (k) => dispatchEvent(new KeyboardEvent("keydown", { key: k, metaKey: true })); key("="); await wait(50); const z = pageZoom(); return z === 1.1`), "page zoom");
await picture("zoomed");
expect(await press(`dispatchEvent(new KeyboardEvent("keydown", { key: "0", metaKey: true })); return pageZoom() === 1`), "zoom reset");
const keys = await evaluate("return Object.keys(localStorage)");
expect(keys.length > 2 && keys.every((k) => k.startsWith("cardinals:")), "storage keys " + keys);
expect(!(await send("Network.getCookies")).cookies.length, "cookie");
expect(await evaluate(`return !(await navigator.serviceWorker.getRegistrations()).length`), "service worker");
const loose = await evaluate(`return [...document.querySelectorAll("a[target=_blank]")].filter((a) => a.rel !== "noopener noreferrer").length`);
expect(!loose, "links without rel");

// The reading pages, and the main views in a narrow window.
const { pages } = await (await fetch(base + "data/site.json")).json();
const narrow = { "#map/F/bounds/down/plg/-/dra/all": "strength", "#literature/LT/bounds/down/plg/-/dra/all/all": "literature",
  "#implications/e/from/down/plg/-/dra": "implications", "#origins/F/history": "origins" };
for (const width of [1440, 414]) {
  await send("Emulation.setDeviceMetricsOverride", { width, height: 900, deviceScaleFactor: 1, mobile: false });
  const size = width === 414 ? "narrow-" : "";
  for (const slug of pages) {
    await open(`review/${slug}.html`);
    const seen = await evaluate(`const page = document.documentElement, formulas = [...document.querySelectorAll(".formula")];
      const middle = formulas[Math.floor(formulas.length / 2)];
      return { text: document.querySelector("article").textContent.length, wide: page.scrollWidth - page.clientWidth, styled: document.querySelectorAll("article [style]").length,
        cut: formulas.filter((f) => f.scrollHeight > f.clientHeight || ["auto", "scroll"].includes(getComputedStyle(f).overflowY)).length, middle: middle ? middle.getBoundingClientRect().top + scrollY : 0 }`);
    expect(seen.text > 500, "reading page is empty");
    expect(seen.wide <= 0, "reading page is wider than the window by " + seen.wide);
    expect(!seen.cut, seen.cut + " formulas cut or with a vertical scroll bar");
    expect(!seen.styled, "style attribute in a reading page");
    await picture(size + "review-" + slug);
    if (seen.middle) {
      await evaluate(`scrollTo(0, ${seen.middle - 300})`);
      await picture(size + "review-" + slug + "-formula");
    }
  }
  if (!size) continue;
  for (const [hash, name] of Object.entries(narrow)) {
    await open(hash);
    await picture(size + name);
  }
}
socket.close();
console.log(JSON.stringify({ problems, loads: Object.keys(first).length + 2 + 2 * pages.length + Object.keys(narrow).length, addresses: visited.count, requests: [...requests].map((r) => r.replace(base, "")).sort(), keys: keys.sort(), pictures }));
