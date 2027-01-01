// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file inference.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: the rules moved to data/implications.js.
// A state describes what is known about the endpoint relative to the original
// hypothesis. Only these rules enter the search. Catalogue links also include
// draft comparisons, interpretations and rank models, which are not premises.
import { rows } from "../data/catalog.js";
import { classOf, rules } from "../data/implications.js";
import { local } from "../data/local.js";

export const wording = {
  same: "Same κ",
  exists: "Implies",
  limit: "Unbounded below κ in V and Vκ",
  rank: "Class-many in Vκ",
  ambient: "Class-many in V",
};
const kindOf = { same: "direct", exists: "direct", limit: "rank", rank: "rank", ambient: "ambient" };
const ids = Object.fromEntries(rows.map((r) => [r.id, r]));
// Rows are accumulated conclusions. Columns are the next single theorem.
// In particular, a second rank cut changes the universe, so rank·rank is absent.
// A limit step is asserted in BOTH V and Vκ. It can be used in either universe.
export const compose = {
  same: { same: "same", exists: "exists", limit: "limit", rank: "rank", ambient: "ambient" },
  exists: { same: "exists", exists: "exists", limit: "exists", ambient: "ambient" },
  limit: { same: "limit", exists: "exists", limit: "limit", ambient: "ambient" },
  rank: { same: "rank", limit: "rank" },
  ambient: { same: "ambient", exists: "exists", limit: "ambient", ambient: "ambient" },
};
const out = new Map(rows.map((r) => [r.id, []]));
for (const r of rules) out.get(r.from).push(r);
export const premises = rules;
export const conclusions = new Map();

const localResults = new Map();
function derive(from) {
  const queue = [], found = new Map();
  function put(mode, to, path) {
    if (from === to || found.has(mode + ":" + to)) return;
    const entry = {
      from,
      to,
      mode,
      path,
      kind: kindOf[mode],
      label: wording[mode],
      archived: path.length === 1 && path[0].archived,
    };
    queue.push(entry);
    found.set(mode + ":" + to, entry);
  }
  function step(e, r) {
    let mode = compose[e.mode][r.mode];
    if (!mode) return;
    const absolute = mode === "rank" && local.has(r.to);
    if (absolute) mode = "limit";
    put(mode, r.to, [...e.path, { ...r, absolute, result: mode }]);
  }
  for (const r of out.get(from)) step({ mode: "same", path: [] }, r);
  for (const e of queue) {
    for (const r of out.get(e.to)) step(e, r);
    if (e.mode !== "same") {
      for (const r of localResults.get(e.to)?.values() || []) step(e, r);
    }
    const named = classOf[e.to];
    if (e.mode === "ambient" && named) {
      put("exists", named, [...e.path, {
        from: e.to,
        to: named,
        mode: "rename",
        result: "exists",
        reason: "This is exactly the named class assertion in V.",
        refs: [],
      }]);
    }
  }
  // Retain distinct same-cardinal and cofinal consequences. Drop weaker
  // duplicate displays only after traversing every state.
  return queue.filter((e) => {
    const has = (mode) => found.has(mode + ":" + e.to);
    if (e.mode === "rank" && has("limit")) return false;
    if (e.mode === "exists" && (has("same") || has("ambient") || has("limit"))) return false;
    return true;
  });
}
// Composition with a cut is not associative. First discharge a local test
// inside its own rank, then reuse that limit theorem under another quantifier.
// E.g. Woodin → strong inside Vδ → high Mitchell order (absolute below δ).
// A class of Woodins thus gives a class of high-order measurables, even
// though the strongness step alone never gives global strongness.
const cuts = new Set(rules.filter((r) => r.mode === "rank").map((r) => r.from));
let changed;
do {
  changed = false;
  for (const from of cuts) {
    if (!localResults.has(from)) localResults.set(from, new Map());
    const lemmas = localResults.get(from);
    for (const e of derive(from)) {
      if (e.path[0].mode !== "rank" || !e.path.at(-1).absolute || lemmas.has(e.to)) continue;
      const chain = [from, ...e.path.map((s) => s.to)].map((id) => ids[id].name).join(" → ");
      lemmas.set(e.to, {
        from,
        to: e.to,
        mode: "limit",
        reason: "Within the inaccessible cut, use " + chain + ". " +
          e.path.map((s) => s.reason).join(" ") +
          " The final test below this cut is absolute to V, so its witnesses can be used outside the rank.",
        refs: [...new Set(e.path.flatMap((s) => s.refs))],
      });
      changed = true;
    }
  }
} while (changed);
for (const r of rows) conclusions.set(r.id, derive(r.id));
export const closure = [...conclusions.values()].flat();
