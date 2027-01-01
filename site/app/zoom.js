// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
// Per-page zoom. Each page of the atlas remembers its own level in local storage.
(function () {
  const PREFIX = "cardinals:zoom:"; // every key of the atlas starts with cardinals:
  const STEPS = [
    25,
    33,
    50,
    67,
    75,
    80,
    90,
    100,
    110,
    125,
    150,
    175,
    200,
    250,
    300,
    400,
    500,
  ];
  function pageId() {
    return location.pathname.replace(/index\.html$/, "");
  }
  const root = document.documentElement;
  let key = PREFIX + pageId();
  let cur = 100, ind = null, indT = null;

  function stored(k) {
    try {
      const v = parseInt(localStorage.getItem(k) || "100", 10);
      return STEPS.indexOf(v) >= 0 ? v : 100;
    } catch {
      return 100;
    }
  }
  function set(pct) {
    cur = pct;
    root.style.zoom = pct === 100 ? "" : String(pct / 100);
    root.style.setProperty("--zf", String(pct / 100));
  }
  set(stored(key));
  globalThis.pageZoom = function () {
    return cur / 100;
  };

  // For a page of text: the same text stays under the top bar
  // over a zoom step (the text reflows, so a plain ratio of the scroll position is not enough).
  // Only the reading copies have an article and a top-level navigation bar.
  function topbarBottom() {
    const tb = document.querySelector("body > nav");
    return tb ? tb.getBoundingClientRect().bottom : 0;
  }
  function measureTopbar() {
    const tb = document.querySelector("body > nav");
    if (tb) root.style.setProperty("--tbh", tb.offsetHeight + "px");
  }
  function topText() {
    const c = document.querySelector("article"), y = topbarBottom();
    if (!c) return null;
    const kids = c.children;
    for (let i = 0; i < kids.length; i++) {
      const r = kids[i].getBoundingClientRect();
      if (r.bottom > y && r.height > 0) {
        return { el: kids[i], frac: Math.max(0, (y - r.top) / r.height) };
      }
    }
    return null;
  }

  // the small "125%" box, bottom right, for a second; styled in both stylesheets
  function show() {
    if (!document.body) return;
    if (!ind) {
      ind = document.createElement("div");
      ind.id = "zoomind";
      document.body.appendChild(ind);
    }
    ind.textContent = cur + "%";
    ind.style.zoom = String(100 / cur); // zoom compounds: this keeps the box the same size
    ind.style.opacity = "1";
    clearTimeout(indT);
    indT = setTimeout(function () {
      ind.style.opacity = "0";
    }, 1100);
  }

  globalThis.addEventListener("keydown", function (e) {
    // Cmd alone, or Cmd-Shift for the '+' and '_' characters; Ctrl-Cmd and Option-Cmd are not ours
    if (!e.metaKey || e.altKey || e.ctrlKey) return;
    const k = e.key, c = e.code;
    let next;
    sync(); // the address may have changed without an event
    const i = STEPS.indexOf(cur);
    if (k === "=" || k === "+" || c === "Equal" || c === "NumpadAdd") {
      next = STEPS[Math.min(STEPS.length - 1, i + 1)];
    } else if (
      k === "-" || k === "_" || c === "Minus" || c === "NumpadSubtract"
    ) next = STEPS[Math.max(0, i - 1)];
    else if (!e.shiftKey && (k === "0" || c === "Digit0" || c === "Numpad0")) {
      next = 100; // Cmd-Shift-0 stays the browser's
    } else return; // every other key is left to the browser
    e.preventDefault();
    const keep = globalThis.scrollY > 0 ? topText() : null;
    set(next);
    measureTopbar();
    if (keep) {
      const r = keep.el.getBoundingClientRect();
      globalThis.scrollBy(0, r.top + keep.frac * r.height - topbarBottom());
    }
    try {
      if (cur === 100) localStorage.removeItem(key);
      else localStorage.setItem(key, String(cur));
    } catch { /* Keep the current size in memory. */ }
    show();
  }, true);

  // The address changed without a reload (another item of a one-address app, or another view
  // when pageId() uses the part after #): another page, so another remembered level.
  function sync() {
    const k = PREFIX + pageId();
    if (k === key) return;
    key = k;
    set(stored(key));
    measureTopbar();
  }
  globalThis.pageZoomSync = sync;
  globalThis.addEventListener("hashchange", sync);
  globalThis.addEventListener("popstate", sync);
  ["pushState", "replaceState"].forEach(function (name) {
    try {
      const orig = history[name];
      history[name] = function () {
        const r = orig.apply(this, arguments);
        sync();
        return r;
      };
    } catch { /* Hash and popstate events still work. */ }
  });
})();
