// The record of a principle: fetched once when it is first asked for, and the elements made from its texts.
// Written by Claude (claude-opus-5-6), 1 January 2027. site/records.py makes the files and has the same list of tags.
import { data, el, records } from "./core.js";

const mathNS = "http://www.w3.org/1998/Math/MathML";
const plain = new Set(["p", "strong", "em", "ul", "ol", "li", "a", "span"]);
const math = new Set(["math", "mrow", "mi", "mo", "mn", "mtext", "msub", "msup", "msubsup", "mfrac", "mspace", "msqrt", "mover",
  "mtable", "mtr", "mtd", "mroot", "munder", "munderover", "mstyle", "mphantom"]);
const attributes = new Set(["class", "display", "mathvariant", "stretchy", "width", "linethickness", "start", "form", "lspace",
  "rspace", "href", "minsize", "maxsize", "scriptlevel", "displaystyle"]);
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

// The class of a statement by its quantifiers, such as Pi^0_2, as it is printed: an upright letter with both numbers.
const letters = { Pi: "Π", Sigma: "Σ" }, spoken = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine"];
export function classOf(name) {
  const [, letter, upper, lower] = name.match(/^(\w+)\^(\d)_(\d)$/);
  return build([["math", {}, ["msubsup", {}, ["mi", { mathvariant: "normal" }, letters[letter]], ["mn", {}, lower], ["mn", {}, upper]]]]);
}
export function spokenClass(name) {
  const [letter, upper, lower] = name.split(/[\^_]/);
  return [letter, spoken[upper], spoken[lower]].join(" ");
}
// The same as a small frame beside the name of a principle, wherever principles are listed by name. Nothing for an entry
// whose record gives no class.
export function classTag(id) {
  const name = records[id]?.class;
  if (!name) return [];
  const tag = el("span", "classTag");
  tag.append(...classOf(name));
  tag.setAttribute("role", "img");
  tag.setAttribute("aria-label", spokenClass(name));
  return [tag];
}

// The same in plain characters, for the text that appears over a name.
export function classText(id) {
  const [letter, upper, lower] = records[id]?.class?.split(/[\^_]/) ?? [];
  return letter ? letters[letter] + "⁰¹"[upper] + "₀₁₂₃₄₅₆₇₈₉"[lower] : "";
}

const kept = new Map(), waiting = new Map();
// The record, if it is there already.
export const ready = (item) => kept.get(item.id);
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
