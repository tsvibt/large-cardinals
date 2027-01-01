// Written by OpenAI Codex (GPT model), 29-31 December 2026. Ported to a static site by Claude (claude-opus-5-6).
export const pageScale = () => globalThis.pageZoom?.() ?? 1;

// Alternating panels and dividers. Use the measured widths as grid weights so
// the untouched panel stays put during a drag and the layout scales on resize.
export function installPanels(grid, prefs, key, minimums) {
  const items = Array.from(grid.children).filter((item) => !item.hidden);
  const panes = items.filter((_, i) => i % 2 === 0);
  const handles = items.filter((_, i) => i % 2 === 1);
  const measure = () => panes.map((pane) => pane.getBoundingClientRect().width / pageScale());
  function apply(widths) {
    grid.style.gridTemplateColumns = widths
      ? widths.map((w, i) => "minmax(" + minimums[i] + "px," + w + "fr)").join(" var(--grip) ")
      : "";
  }
  function save(widths) {
    apply(widths);
    prefs.setItem(key, JSON.stringify(widths));
  }
  let saved;
  try {
    saved = JSON.parse(prefs.getItem(key));
  } catch { /* Keep the automatic layout for an unreadable preference. */ }
  apply(Array.isArray(saved) && saved.length === panes.length &&
      saved.every((w) => Number.isFinite(w) && w > 0) ? saved : null);

  let drag;
  handles.forEach((handle, i) => {
    handle.tabIndex = 0;
    handle.title = "Drag or use ← → to resize. Double-click or press Enter to reset.";
    handle.setAttribute("role", "separator");
    handle.setAttribute("aria-orientation", "vertical");
    const min = minimums[i];
    const max = (w) => w[i] + w[i + 1] - minimums[i + 1];
    function announce(w) {
      handle.setAttribute("aria-valuemin", Math.round(min));
      handle.setAttribute("aria-valuemax", Math.round(max(w)));
      handle.setAttribute("aria-valuenow", Math.round(w[i]));
      handle.setAttribute("aria-valuetext", Math.round(w[i]) + " pixels");
    }
    function move(start, dx) {
      const w = start.slice();
      w[i] = Math.max(min, Math.min(max(start), start[i] + dx));
      w[i + 1] = start[i] + start[i + 1] - w[i];
      announce(w);
      return w;
    }
    handle.onfocus = () => announce(measure());
    handle.onpointerdown = (e) => {
      if (drag || e.button !== 0 || !e.isPrimary || e.ctrlKey || e.metaKey || e.altKey) return;
      handle.setPointerCapture(e.pointerId);
      drag = { id: e.pointerId, x: e.clientX, start: measure(), before: grid.style.gridTemplateColumns };
      handle.classList.add("dragging");
    };
    handle.onpointermove = (e) => {
      if (drag?.id !== e.pointerId) return;
      apply(move(drag.start, (e.clientX - drag.x) / pageScale()));
    };
    function finish(e) {
      if (drag?.id !== e.pointerId) return;
      const { start, x, before } = drag;
      drag = null;
      handle.classList.remove("dragging");
      if (e.type === "pointerup" && e.clientX !== x) save(move(start, (e.clientX - x) / pageScale()));
      else {
        grid.style.gridTemplateColumns = before;
        announce(start);
      }
    }
    handle.onpointerup = handle.onpointercancel = handle.onlostpointercapture = finish;
    function reset() {
      save(null);
      announce(measure());
    }
    handle.ondblclick = (e) => {
      if (!e.altKey && !e.ctrlKey && !e.metaKey) reset();
    };
    handle.onkeydown = (e) => {
      if (drag || e.altKey || e.ctrlKey || e.metaKey) return;
      const step = e.shiftKey ? 48 : 12;
      if (e.key === "Enter") reset();
      else if (e.key === "ArrowLeft") save(move(measure(), -step));
      else if (e.key === "ArrowRight") save(move(measure(), step));
      else if (e.key === "Home") save(move(measure(), -Infinity));
      else if (e.key === "End") save(move(measure(), Infinity));
      else return;
      e.preventDefault();
    };
  });
}
