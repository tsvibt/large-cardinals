// The panel of a principle, ours or from the literature: one column with the statement, the bounds, the relatives, and
// folds for the rest. Below the bounds stands what is checked in Lean. What it shows comes from the record of the principle (record.js).
// Written by Claude (claude-opus-5-6), 1 January 2027.
import {
  $, badge, button, controls, describe, detail, div, el, go, hint, ids, lean, literatureTag, memberLink, openReports, prefs, records,
  reference, select, stacked, state, title,
} from "./core.js";
import { build, classOf, classTag, leanWords, load, noLean, point, ready } from "./record.js";
import { glyph } from "./art.js";

let drawn, address; // the entry in the panel, and the address it was drawn for
let asked; // the bound that a bar on the map asked for
let top; // the blocks of the panel that something can scroll to
const folds = new Set(); // what the reader has opened, for as long as the entry stays

const texts = (cls, ...parts) => {
  const p = el("p", cls);
  p.append(...parts.flatMap((x) => typeof x === "string" ? el("span", "", x) : x));
  return p;
};
const frame = (p) => p.status ? "lit-" + p.status : "projectGroup";

// ---- sources ----

// One source: a link, or its name alone where the text has no page to open.
function source(s) {
  if (s.entry === state.id) return null; // the page of the entry itself stands under "Data and files"
  if (s.ref) {
    const found = reference(s.ref);
    return found && point(el("a", "", found[0]), found[1]);
  }
  if (s.entry) {
    const a = memberLink(ids[s.entry], "");
    a.textContent = describe(ids[s.entry]);
    return a;
  }
  const made = s.href ? point(el("a", "", s.label), s.href) : el("span", "", s.label);
  if (s.path) made.title = s.path;
  return made;
}
function sourceLine(list, cls = "sourceLine") {
  const line = el("p", cls), plain = [];
  for (const made of list.map(source)) if (made) made.href ? line.append(made) : plain.push(made);
  if (plain.length) {
    const rest = el("span", "", "In the repository: ");
    plain.forEach((name, i) => rest.append(...(i ? [el("span", "", "; ")] : []), name));
    line.append(rest);
  }
  return line.children.length ? [line] : [];
}
// Reviews, pages of principles and Lean files have a place of their own further down. They stand here only when a bound
// names nothing else.
function main(list, more) {
  const first = list.filter((s) => !s.entry && !/^(?:reviews|principles|lean)\//.test(s.path ?? "") || s.href?.startsWith("note/"));
  return first.length || more ? first : list.slice(0, 1);
}

// ---- header ----

function header(p) {
  const { row = [], why = {}, line, beautiful } = records[p.id] ?? {};
  const head = div("principleHead");
  const back = button(state.view === "map" ? "↑ Map" : "↑ List", () => {
    $("#workspace").scrollIntoView();
    $("#stripDetails").focus({ preventScroll: true });
  }, "small return");
  const names = div("nameLine"), h2 = el("h2", "", p.name);
  names.append(glyph(p.features, 34), el("b", "code", p.id), h2, ...classTag(p.id));
  if (row.length) {
    const nav = el("nav", "familyRow");
    nav.setAttribute("aria-label", "Variants and equivalents");
    for (const group of row) {
      const part = el("span", "familyGroup");
      for (const code of group) {
        const a = memberLink(ids[code], "memberId " + frame(ids[code]));
        a.textContent = code;
        part.append(hint(a, [code, ids[code].name, why[code]].filter(Boolean).join(", ")));
      }
      nav.append(part);
    }
    const first = div("rowLine");
    first.append(nav, back);
    head.append(first);
  } else names.append(back);
  head.append(names);
  if (p.status) {
    const from = div("fromLine"), known = reference(p.source), words = line ? build(line) : [p.by];
    const a = known ? point(el("a"), known[1]) : el("span");
    a.append(...words.map((x) => typeof x === "string" ? el("span", "", x) : x));
    from.append(literatureTag(), a, badge(p.status));
    if (p.extra?.status === "issue" && p.status !== "issue") from.append(badge("issue"));
    head.append(from);
  }
  // Whoever looks for the formal status finds it under the name, and the details one press away.
  const extent = records[p.id]?.leanExtent;
  if (extent) {
    const line = div("leanStatusLine");
    line.append(button(leanWords[extent][0] + " ›", () => show(top?.lean), "toLean"));
    head.append(line);
  }
  if (beautiful) {
    head.append(texts("quiet", "Recorded as especially simple and beautiful: " + beautiful.reason +
      " (" + beautiful.by + ", " + beautiful.date + ")"));
  }
  return head;
}

// ---- the blocks ----

function block(name, heading) {
  const part = el("section", "principlePart " + name);
  part.append(el("h3", "", heading));
  return part;
}
// Blocks that differ from the base statement of the family carry a line at their left. The switch for the lines stands
// beside the heading, and the choice is remembered.
function definition(record) {
  const part = block("definitionPart", "Definition");
  if (record.statement.length) {
    const text = div("statementText");
    text.append(...build(record.statement));
    if (record.base) {
      const head = div("definitionHead");
      const show = (on) => {
        text.classList.toggle("marked", on);
        b.setAttribute("aria-pressed", String(on));
      };
      const b = button("Mark differences from " + record.base, () => {
        const on = prefs.getItem("differences") === "off";
        prefs.setItem("differences", on ? "on" : "off");
        show(on);
      }, "differences");
      show(prefs.getItem("differences") !== "off");
      head.append(part.children[0], b);
      part.replaceChildren(head);
    }
    part.append(text);
  } else {
    part.append(texts("", "Statement not yet written up here."));
    if (record.note.length) part.append(texts("quiet", ...build(record.note)));
    part.append(...sourceLine(record.from));
  }
  if (record.problems.some((x) => asPrinted[x.kind])) {
    const line = texts("quiet", "The text as printed has a known problem; see ");
    line.append(button("Strength bounds", () => show(top.problems), "textLink"));
    part.append(line);
  }
  if (record.statement.length && ["repository note", "site entry only"].includes(record.basis)) {
    part.append(texts("quiet", "This wording was not compared with the printed text."));
  }
  return part;
}

const sides = { upper: "Upper bound", exact: "Exact strength", lower: "Lower bound" };
const kindOf = (b) => b.status !== "proved" ? "goal" : b.how === "Lean-checked" ? "lean" : "paper";
const argued = {
  "Lean-checked": ["checked in Lean"],
  published: ["published result"],
  "claimed in a manuscript": ["proof claimed in a manuscript"],
  announced: ["announced, without a proof"],
  draft: ["paper argument", "draft"],
  "checked by a second reader": ["paper argument", "checked by a second reader"],
};
const over = (name) => [el("span", "", /^Lean/.test(name[0]) ? "in " : "over "), ...build(name)];
// Parts of a quiet line, with a dot between them.
function dotted(cls, parts) {
  const line = el("p", cls);
  parts.filter((x) => x?.length).forEach((part, i) => {
    if (i) line.append(el("span", "", " · "));
    line.append(...(typeof part === "string" ? [el("span", "", part)] : part));
  });
  return line.children.length ? [line] : [];
}
// The lower end of a bar that the map draws hollow needs something that is not proved there. The panel says the same.
const hollow = (b, kind) => b.side === "lower" && ids[drawn].ranges.some((r) => r.conditional && r.kind === kind && r.bottom === b.at);
// The name of a theorem, which leads to its line in the repository, and its file.
function theoremLine(x) {
  const line = el("p", "leanLine"), name = x.href ? point(el("a"), x.href) : el("span");
  name.append(el("code", "", x.name));
  line.append(name, el("small", "", x.file));
  return line;
}
function claim(b, kind) {
  const box = div("bound " + kind), head = el("p", "boundHead");
  box.dataset.kind = kind;
  if (b.at) box.dataset.at = b.at;
  if (sides[b.side]) head.append(el("strong", "", sides[b.side]));
  if (b.at) {
    const to = hint(button(title(b.at) + " ›", () => select(b.at), "boundAt"), title(b.at) + ", show this landmark");
    head.append(to);
  }
  if (head.children.length) box.append(head);
  box.append(texts("boundClaim", ...build(b.claim ?? b.text)));
  const words = b.unread ? ["published result, not confirmed here from the cited text"] : [...(argued[b.checked] ?? [])];
  if (b.reader) words.push(words.pop() + ": " + b.reader);
  box.append(...dotted("quiet", [b.over && over(b.over), ...words, hollow(b, kind) && "conditional"]));
  if (b.assumes) box.append(texts("quiet", "Assumes: ", ...build(b.assumes)));
  if (b.remark) box.append(texts("quiet", ...build(b.remark)));
  if (b.lean) box.append(theoremLine(b.lean));
  box.append(...sourceLine(main(b.sources, !!b.lean)));
  return box;
}
function fold(name, heading, ...parts) {
  const made = el("details", "fold"), summary = el("summary", "", heading);
  made.dataset.fold = name;
  made.open = folds.has(name);
  made.ontoggle = () => folds[made.open ? "add" : "delete"](name);
  made.append(summary, ...parts);
  return made;
}
function group(name, heading, list) {
  if (!list.length) return [];
  const order = Object.keys(sides), rank = (b) => sides[b.side] ? order.indexOf(b.side) : order.length;
  const sorted = list.map((b) => [b, b.status ? kindOf(b) : "goal"]).sort(([a], [b]) => rank(a) - rank(b));
  const box = div("boundGroup");
  box.append(el("h4", "", heading));
  let first = sorted, rest = [];
  if (sorted.length > 3) {
    first = sorted.filter(([b]) => b.main);
    // Questions, and groups without a main bound, show the first ones.
    if (!first.length) first = sorted.slice(0, 2);
    rest = sorted.filter((x) => !first.includes(x));
  }
  box.append(...first.map((x) => claim(...x)));
  if (rest.length) {
    box.append(fold(name, (name === "open" ? "More questions (" : "More bounds (") + rest.length + ")", ...rest.map((x) => claim(...x))));
  }
  return [box];
}
function strength(record) {
  // Where nobody compared the record with the cited work, a published bound is known here only from other texts.
  const unread = ["repository note", "site entry only"].includes(record.basis);
  const part = block("strengthPart", "Strength bounds"), bounds = record.bounds.map((b) => ({ ...b, unread: unread && b.checked === "published" }));
  const proved = bounds.filter((b) => b.status === "proved");
  const firm = proved.filter((b) => ["Lean-checked", "checked by a second reader", "published"].includes(b.checked));
  const loose = proved.filter((b) => !firm.includes(b)), drafts = loose.filter((b) => b.checked === "draft").length;
  part.append(
    ...group("proved", "Proved", firm),
    ...group("loose", !drafts ? "Claimed or announced" : drafts === loose.length ? "Draft proofs" : "Drafts, claims and announcements", loose),
    ...group("conjectured", "Conjectured", bounds.filter((b) => b.status === "conjectured")),
    ...group("open", "Open", [...bounds.filter((b) => b.status === "open"), ...record.questions]),
  );
  const missing = ["upper", "lower"].filter((side) => !proved.some((b) => [side, "exact"].includes(b.side)));
  // Of a statement that fails or is trivial as printed there is nothing to say here. "Known problems" says it.
  const broken = missing.length === 2 && record.problems.some((x) => asPrinted[x.kind]);
  if (missing.length && !broken) part.append(texts("quiet", missing.map((side) => "No " + side + " bound is known here.").join(" ")));
  if (record.problems.length) {
    const box = div("boundGroup");
    box.append(el("h4", "", "Known problems"));
    for (const x of record.problems) {
      const item = div("bound problem");
      item.append(el("p", "boundHead", ""), texts("boundClaim", ...build(x.text)), ...sourceLine(main(x.sources)));
      item.children[0].append(el("strong", "", problemNames[x.kind] ?? x.kind[0].toUpperCase() + x.kind.slice(1)));
      box.append(item);
    }
    part.append(box);
    top.problems = box;
  }
  return part;
}

// ---- the work in Lean ----

// One theorem: what it says, its name, and what it assumes. A bound comes with its side.
function theorem(x) {
  const box = div("leanTheorem");
  if (x.side) box.append(el("p", "boundHead", ""));
  if (x.side) box.children[0].append(el("strong", "", sides[x.side]));
  box.append(texts("boundClaim", ...build(x.says)));
  if (x.assumes) box.append(texts("quiet", "Assumes: ", ...build(x.assumes)));
  if (x.checked === "draft") box.append(texts("quiet", "draft, its build has not been confirmed"));
  box.append(theoremLine(x));
  return box;
}
// The first ones, and the others in a fold.
function shortened(name, heading, more, list, first) {
  if (!list.length) return [];
  const box = div("boundGroup"), rest = list.slice(first);
  box.append(el("h4", "", heading), ...list.slice(0, first));
  if (rest.length) box.append(fold(name, more + " (" + rest.length + ")", ...rest));
  return [box];
}
function formal({ bounds, lean: work }) {
  const part = block("leanPart", "Lean");
  if (!work) {
    part.append(texts("quiet", noLean));
    return part;
  }
  const [words, meaning] = leanWords[work.extent], order = Object.keys(sides);
  const status = texts("leanStatus", el("strong", "", words + "."), " " + meaning);
  const proved = bounds.filter((b) => b.lean).sort((a, b) => b.main - a.main || order.indexOf(a.side) - order.indexOf(b.side));
  const mains = proved.filter((b) => b.main).length || 2;
  part.append(
    status,
    ...shortened("leanBounds", "Bounds", "More bounds", proved.map((b) => theorem({ ...b.lean, side: b.side, says: b.claim, assumes: b.assumes })), mains),
    ...shortened("leanTheorems", proved.length ? "Other theorems" : "Theorems", "More theorems", work.theorems.map(theorem), 3),
  );
  if (work.open.length) {
    const box = div("boundGroup");
    box.append(el("h4", "", "Not in Lean"), ...work.open.map((x) => {
      const item = div("leanOpen");
      item.append(texts("boundClaim", ...build(x.text)), ...sourceLine(x.sources));
      return item;
    }));
    part.append(box);
  }
  const box = div("boundGroup");
  box.append(el("h4", "", "Build"), ...work.packages.map((name) => texts("quiet", "Package ", el("code", "", name), ": " + lean.states[name])), texts("quiet", lean.review));
  part.append(box);
  return part;
}
// Headings of the known problems: first those of a text as it is printed, then the others.
const asPrinted = {
  "counterexample to the printed text": "Counterexample to the printed text",
  "true for a trivial reason": "The printed text is trivially true",
  "elementary proof of the printed text": "The printed text has an elementary proof",
  "printed claims that cannot both hold": "The printed claims cannot both hold",
};
const problemNames = { ...asPrinted, refuted: "A related claim, refuted", "gap in the cited proof": "Gap in a proof", corrected: "Correction" };
const known = {
  "Lean-checked": "checked in Lean", "paper argument": "paper argument", "announced in the literature": "announced",
  "proved in the literature": "from the literature",
};
function relatives(record) {
  if (!record.related.length) return [];
  const part = block("relatedPart", "Related principles");
  for (const x of record.related) {
    const line = div("relative"), p = ids[x.code];
    let name;
    if (p) {
      name = memberLink(p, "relativeName");
      name.textContent = p.name;
      name.append(...classTag(p.id));
    } else name = x.href ? point(el("a", "relativeName", x.name), x.href) : el("span", "relativeName", x.name);
    const text = el("span", "relation");
    text.append(...build(x.text));
    if (x.over) text.append(el("span", "", ", "), ...over(x.over));
    // What is only a comparison needs no argument.
    const how = x.how === "paper argument" && !x.over ? "" : known[x.how] ?? x.how;
    if (how && x.lean) text.append(el("small", "", " · "), point(el("a", "", how), x.lean));
    else if (how) text.append(el("small", "", " · " + how));
    line.append(el("b", "code", p ? p.id : ""), name, text);
    part.append(line);
  }
  return [part];
}

// ---- the folds ----

function list(items) {
  const ul = el("ul", "plainList");
  for (const parts of items) {
    const li = el("li");
    li.append(...parts);
    ul.append(li);
  }
  return ul;
}
const say = (text) => el("span", "", text);
function files(p, record) {
  const items = [], { complexity } = record;
  if (record.page) {
    const page = record.page.href ? point(el("a", "", record.page.path), record.page.href) : el("code", "", record.page.path);
    items.push([say("Page in the repository: "), page]);
  }
  const theorems = [...record.bounds.flatMap((b) => b.lean ?? []), ...(record.lean?.theorems ?? [])];
  const names = new Map(theorems.map((x) => [x.file, x.href?.split("#")[0]]));
  for (const [file, href] of names) items.push([say("Lean file: "), href ? point(el("a", "", file), href) : el("code", "", file)]);
  if (complexity.written) {
    const parts = [say("Counting quantifiers: "), ...classOf(complexity.written), say(" as written, " + (complexity.stated ? "as a source says." : "counted for this record."))];
    if (complexity.lower) {
      parts.push(say(" Equivalent "), ...over(complexity.lower.over), say(" to a "), ...classOf(complexity.lower.class), say(" statement."));
    }
    if (complexity.text.length) parts.push(say(" "), ...build(complexity.text));
    items.push(parts);
  } else items.push([say("Counting quantifiers: not yet classified. "), ...build(complexity.text)]);
  if (record.nature === "model-fragment construction") items.push([say("This statement asks for finite pieces of a model of a theory.")]);
  if (record.writer) items.push([say("Record written by " + record.writer + ".")]);
  if (record.lean?.writer) items.push([say("Part on Lean written by " + record.lean.writer.replace(/\.?$/, "."))]);
  const readers = {
    "confirmed against the source": "A second AI reader compared it with its source and confirmed it.",
    corrected: "A second AI reader compared it with its source and corrected it.",
    "could not be confirmed": "A second AI reader could not confirm it against the source.",
  };
  if (readers[record.reader]) items.push([say(readers[record.reader])]);
  return items;
}
function rest(p, record) {
  const made = [], add = (name, heading, ...parts) => parts.length && made.push(top[name] = fold(name, heading, ...parts));
  if (record.history.length) {
    const text = div("historyText");
    text.append(...build(record.history));
    add("history", "History", text);
  }
  const cited = record.sources.map(source).filter(Boolean).map((x) => [x]);
  if (cited.length) add("sources", "Sources", list(cited));
  if (record.reviews.length) {
    add(
      "reviews",
      "Reviews",
      texts("quiet", "Read by AI readers. This is not peer review."),
      list(record.reviews.map((x) => {
        const claim = el("span");
        claim.append(...build(x.claim));
        const line = [claim, say(" · "), el("b", "", x.verdict)];
        const text = x.summary?.href ? point(el("a", "", "summary"), x.summary.href) : null;
        return text ? [...line, say(" · "), text] : line;
      })),
    );
  }
  const data = files(p, record);
  if (data.length) add("files", "Data and files", list(data));
  const box = div("principleFolds");
  box.append(...made);
  return made.length ? [box] : [];
}
function foot(p) {
  const line = div("principleFoot");
  if (state.view !== "map" && p.ranges.length) {
    line.append(button("Show on map", () =>
      go({
        view: "map",
        enabled: controls,
        ...(state.view === "literature" ? { scope: state.status === "review" ? "review" : "literature" } : {}),
      }), "textLink"));
  }
  if (p.status && state.view !== "literature") {
    line.append(button("Show in Literature", () => openReports(state.scope === "review"), "textLink"));
  }
  return line.children.length ? [line] : [];
}

// ---- drawing ----

function show(part) {
  if (!part) return;
  if (stacked()) part.scrollIntoView({ block: "start" });
  else detail.scrollTop += part.getBoundingClientRect().top - detail.getBoundingClientRect().top - 8;
}
// The bound that a bar on the map stands for: the same kind of evidence at the same landmark, or else the first of its kind.
function showAsked() {
  const bounds = [...detail.querySelectorAll(".bound")];
  const same = bounds.filter((x) => x.dataset.kind === asked.kind);
  const found = same.find((x) => x.dataset.at === asked.at) ?? same[0];
  if (!found) return show(top.strength);
  const closed = found.closest("details");
  if (closed) closed.open = true;
  found.classList.add("found");
  if (!stacked()) show(found);
  const { ends } = asked;
  setTimeout(() => {
    found.classList.remove("found");
    if (asked?.ends === ends) asked = null;
  }, Math.max(0, ends - Date.now()));
}
export function showBound(id, kind, at) {
  asked = { id, kind, at, ends: Date.now() + 2500 };
  if (drawn === id && top?.strength) showAsked();
}

function fill(p, body, record) {
  body.removeAttribute("aria-busy");
  top = {};
  const strengths = strength(record), leans = formal(record), rests = rest(p, record);
  body.replaceChildren(definition(record), strengths, leans, ...relatives(record), ...rests, ...foot(p));
  top.strength = strengths;
  top.lean = leans;
}
// Older addresses name a part: the bounds, or the history. On a narrow screen the panel is below the map, and the page
// stays at the map, which such an address also names.
function toPart() {
  if (state.tab === "history" && top.history) top.history.open = true;
  const part = { bounds: top.strength, history: top.history }[state.tab];
  if (part && !stacked()) show(part);
}
export function principle(p) {
  const fresh = drawn !== p.id, arrived = fresh || address !== state.tab, place = detail.scrollTop;
  drawn = p.id;
  address = state.tab;
  top = null;
  if (fresh) folds.clear();
  if (asked && asked.id !== p.id) asked = null;
  const panel = el("article", "principle"), body = div("principleBody");
  panel.append(header(p), body);
  detail.replaceChildren(panel);
  const finish = (record) => {
    fill(p, body, record);
    if (!fresh) detail.scrollTop = place;
    if (asked) showAsked();
    else if (arrived) toPart();
  };
  detail.scrollTop = 0;
  const record = ready(p);
  if (record) return finish(record);
  const ask = () => {
    body.setAttribute("aria-busy", "true");
    body.replaceChildren();
    const slow = setTimeout(() => body.replaceChildren(texts("quiet", "Loading")), 500);
    // By the time the answer is there, another entry or a newer drawing may stand in the panel.
    const here = () => panel.isConnected !== false && detail.children[0] === panel;
    load(p).then(() => {
      if (here()) finish(ready(p));
    }, () => {
      if (!here()) return;
      body.removeAttribute("aria-busy");
      body.replaceChildren(texts("quiet", "This could not be loaded."), button("Try again", ask, "small"));
    }).finally(() => clearTimeout(slow));
  };
  ask();
}
export function leave() {
  drawn = address = top = null;
}
