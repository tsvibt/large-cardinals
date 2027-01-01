// The record of a principle: fetched once when it is first asked for, and the elements made from its texts.
// Written by Claude (claude-opus-5-6), 1 January 2027. site/records.py makes the files and has the same list of tags.
import { data, el, ids, records, sources } from "./core.js";
import { comparisons, moreSources } from "../data/details.js";
import { origins, references } from "../data/catalog.js";

const mathNS = "http://www.w3.org/1998/Math/MathML";
const plain = new Set(["p", "strong", "em", "ul", "ol", "li", "a", "span"]);
const math = new Set(["math", "mrow", "mi", "mo", "mn", "mtext", "msub", "msup", "msubsup", "mfrac", "mspace", "msqrt", "mover",
  "mtable", "mtr", "mtd"]);
const attributes = new Set(["class", "display", "mathvariant", "stretchy", "width", "linethickness", "start", "form", "lspace",
  "rspace", "href"]);
const address = /^(?:#|note\/|review\/|https:\/\/)/;

// An address, checked. Links to other servers open in a new tab.
export function point(a, href) {
  if (!address.test(href)) throw Error("address not allowed: " + href);
  a.href = href;
  if (href.startsWith("https:")) {
    a.target = "_blank";
    a.rel = "noopener noreferrer";
  }
  return a;
}
// Text, or ["tag", {attributes}, ...children].
function make(node) {
  if (typeof node === "string") return document.createTextNode(node);
  const [tag, given, ...children] = node;
  if (!plain.has(tag) && !math.has(tag)) throw Error("element not allowed: " + tag);
  const made = plain.has(tag) ? el(tag) : document.createElementNS(mathNS, tag);
  for (const [name, value] of Object.entries(given)) {
    if (!attributes.has(name)) throw Error("attribute not allowed: " + name);
    if (name === "href") point(made, value);
    else made.setAttribute(name, value);
  }
  made.append(...children.map(make));
  return made;
}
export const build = (tree) => tree.map(make);

const kept = new Map(), waiting = new Map();
// What is there already, without waiting: the record, or for an entry without one what the older data says.
export function ready(item) {
  return records[item.id]?.file ? kept.get(item.id) : fromOld(item);
}
export function load(item) {
  const file = records[item.id].file;
  if (!waiting.has(item.id)) {
    waiting.set(item.id, fetch(data("principles/" + file + ".json")).then(async (answer) => {
      if (!answer.ok) throw Error("status " + answer.status);
      kept.set(item.id, await answer.json());
    }).catch((err) => {
      waiting.delete(item.id); // the next try asks again
      throw err;
    }));
  }
  return waiting.get(item.id);
}

// An entry without a record: its bounds, problems and relatives from the data that draws the map, in the form of a record.
// The older wording of the statement is left out, because it was never compared with its source line by line.
const literature = {
  published: ["proved in the literature", "published"],
  claim: ["proved in the literature", "claimed in a manuscript"],
  announced: ["announced in the literature", "announced"],
};
const cite = (keys) => keys.map((key) => references[key] ? { ref: key } : { label: sources[key].label, href: sources[key].page });
export function fromOld(p) {
  const bounds = [], questions = [], problems = [], related = [], from = cite([p.source, ...(moreSources[p.id] ?? [])]);
  for (const r of p.ranges) {
    const cited = cite(r.refs), parts = [["upper", r.top, r.upper], ["lower", r.bottom, r.lower]].filter(([, , text]) => text);
    parts.forEach(([side, at, text], i) => {
      const remark = i === parts.length - 1 && r.audit ? [r.audit] : null;
      if (r.kind === "goal") questions.push({ text: [text], at, sources: cited, remark });
      else {
        const [how, checked] = r.kind === "lean" ? ["Lean-checked", "Lean-checked"] : literature[p.status] ?? ["paper argument", "draft"];
        const conditional = r.conditional && side === "lower";
        bounds.push({ status: "proved", side, main: true, how, checked, claim: [text], at, sources: cited, remark, conditional });
      }
    });
  }
  if (p.extra) {
    const text = [p.extra.title + ". " + p.extra.text], cited = cite(p.extra.refs);
    if (p.extra.status === "issue") problems.push({ text, kind: "issue in the text", sources: cited });
    else if (literature[p.extra.status]) {
      const [how, checked] = literature[p.extra.status];
      bounds.push({ status: "proved", main: true, how, checked, claim: text, at: null, sources: cited });
    } else bounds.push({ status: "conjectured", main: true, how: null, checked: null, claim: text, at: null, sources: cited });
  }
  const relate = (code, text) => {
    if (ids[code]?.shape && !related.some((x) => x.code === code)) related.push({ code, text: [text], how: null });
  };
  for (const [a, b] of origins) {
    if (a === p.id) relate(b, "developed from this one");
    if (b === p.id) relate(a, "this one was developed from it");
  }
  for (const code of comparisons[p.id] ?? []) relate(code, "for comparison");
  return { code: p.id, statement: [], note: [], from, bounds, questions, problems, related, history: [], sources: from, reviews: [] };
}
