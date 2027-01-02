// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file app.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: moved out of the code, a section on authorship added, the section on coverage restated.
// Changed on 2027-01-01 by Claude (claude-opus-5-6): what “reported as checked in Lean” means, where the key is, what a tick marks, and where the notes are.
// Changed on 2027-01-01 by Claude (claude-opus-5-6): the glyphs, and the buttons for the form of a statement.
// Changed on 2027-01-01 by Claude (claude-opus-5-6): the part on Lean in the panels.
// [heading, text]. {notes} becomes the number of notes.
export const guide = [
  [
    "What this is, and who made it",
    "Large cardinals are assumptions about very large infinite sets. They cannot be proved in ordinary set theory, and they are compared by strength. The atlas collects short statements about finite objects and shows, for each one, which large cardinal assumption is reported to prove it and what it is reported to imply.\n\nThe principles, drafts and summaries were written by AI systems, OpenAI Codex (GPT models) and Anthropic Claude models, under the direction of Tsvi Benson-Tilsen. Nothing here is peer reviewed. Drafts are for checking.\n\nLean is a program that checks every step of a formal proof. “Reported as checked in Lean” means that a note of the project says that Lean accepted a proof of the named theorem. The atlas repeats the note. The theorem can have hypotheses of its own. The panel of an entry says which results these are, and what they assume.\n\nThe button Key above the map explains every mark on it. The button News at the right opens what is new.",
  ],
  [
    "Reading the map",
    "Paper spans run from narrowest on the left to widest on the right, measured in visible rows. One-sided bounds come last. Disjoint ranges may share space. All visible evidence counts when checking for collisions. Changing the folds can change the order.",
  ],
  [
    "Numbered boxes",
    "A count such as ×3 groups entries with matching visible tracks. Shared bounds alone do not imply equivalence. Project and literature entries stay separate. Hover for names, then click a box or bar to choose an entry. The buttons above its name lead to variants and equivalent statements. The filters change the groups.",
  ],
  [
    "Literature",
    "Gold LIT tabs identify external principles. Solid, dashed and dotted borders mark publications, manuscript proof claims and announcements. A question mark flags an additional conjecture and ! flags an issue in the text. Status filters include secondary reports. Published records provenance only. On Strength, Expanded review includes the local star and descent variants. Literature lists the external sources, including unplaced checks.",
  ],
  [
    "Variants",
    "Use + beside a family to show its variants. Endpoints stay visible when folded. Search includes hidden rows. Entries marked ↝ are filed by topic only. Their height implies no comparison. In particular, Berkeley and Reinhardt are stated without Choice. Only labelled arrows state implications.",
  ],
  [
    "Notation",
    "V is the universe, Vα the sets of rank below α. The critical point of an elementary embedding is the first ordinal it moves. A club is a closed unbounded set. A stationary set meets every club. Class-many means unbounded in the ordinals of the indicated universe.",
  ],
  [
    "Forms such as Π⁰₂",
    "The small frame beside a name gives the form of the statement by its quantifiers, exactly as it is written here. Π⁰₁ means “for all numbers”, followed by something that a finite check decides. Π⁰₂ means “for every number there is another”, followed by a finite check. Σ begins with “there is”. A raised 1 in place of the 0 stands for a quantifier over infinite sets. A quantifier with a computable bound does not count. Some statements are equivalent to one of a simpler form. The panel says so under “Data and files”, with the theory in which that is argued. It also says why an entry has no such frame.\n\nThe buttons with these forms above the map and the list hide and show the entries of each form. “none” stands for the entries without a form. Pressing one with the Shift key shows that form alone, and All brings every form back. The search finds hidden entries as well, and choosing one shows its form again.",
  ],
  [
    "Evidence",
    "Select an icon or a bar for the statement, bounds and sources. Select a row for definitions and implications. R₁ denotes uniform Σ₁ soundness and R₂ denotes uniform Π⁰₂ reflection. A label at a shared lower endpoint applies to both colors. The order follows broad strength landmarks. Spacing carries no numerical meaning and nearby rows need not be adjacent in strength.",
  ],
  [
    "Endpoints can measure different things",
    "The stronger end names a sufficient hypothesis. The weaker end names a consequence, often over Peano arithmetic (PA). A bar pairs two claims. It does not assert strictness, equivalence or a value at the midpoint. Some pins mark a named consequence of a more specific theory described in the panel.",
  ],
  [
    "Marks and checks",
    "Blue circles mark paper arguments, including drafts. Green squares mark Lean results as reported by the project. A hollow lower pin needs an external input. A tick stands at an end whose bound is checked, by a second AI reader or in Lean. The panel says by whom, and what the bound assumes. A paper end of the project without a tick is a draft, or rests on one. A short cap shows only an upper result on this scale. A double ring means equivalence. Amber diamonds mark open targets, without assuming anyone endorses a conjecture.",
  ],
  [
    "Work in Lean",
    "The panel of every principle has a part “Lean” below the bounds. It opens with one of five lines. “Bounds checked in Lean”: Lean accepts a proof of at least one bound. “Partly formalized in Lean”: Lean checks some theorems about the principle, but none of its bounds. “Only a related statement is in Lean”: the theorems concern another principle. “Only drafts in Lean”: no build of the files is confirmed yet. “No Lean work yet”: no theorem is recorded. Then come the theorems, each with what it says and what it assumes, and what is not in Lean. An assumption named there is not proved in Lean. The green squares, the filter Lean and the tick of a glyph stand for bounds only. In the list and the search a small frame “Lean: part” marks a principle that is partly formalized.",
  ],
  [
    "What is being compared?",
    "Con(T) rules out coded contradictions. R(T) is uniform arithmetic Σ₁ reflection, requiring witnesses for proved existential numerical statements. Π⁰₂ reflection concerns universal-existential numerical statements. A theorem for ordinary naturals can leave an internal derivation in the theory open.",
  ],
  [
    "The glyph of a principle",
    "Every principle has one glyph, the same in every view, with five marks. The picture, with its color, says which large cardinal or theory the principle was drawn from. This follows the arrows under Origins and is not a bound. The outline gives the form of the statement: round for Π⁰₁, and more corners for more quantifiers. A solid glyph is from this project, an open one from the literature. The sign at the lower corner says how well the best supported bound is checked. The scale at the right edge repeats the bar of the map, with the strongest assumptions at the top. A grey glyph with a broken outline is a model fragment: the principle asks for finite fragments of models. This is a judgment about the statement, independent of strength or proof quality. The key above the map shows each mark with its meaning.",
  ],
  [
    "How to follow an implication",
    "The map shows selected arrows and can skip folded intermediates. Select a landmark and choose Implications. From lists consequences and To reverses the query. Click a result for a shortest recorded chain with sources. Colours separate ordinary implication, a proper class inside Vκ, and a proper class in V. Some results occur in more than one group.",
  ],
  [
    "What the computation uses",
    "Only listed rules enter the calculation. A witness at the same κ preserves unboundedness. A smaller witness need not. An internal chain stays in Vκ unless the target has a local test absolute to V. The explorer distinguishes this case. A second cut to a smaller universe cannot simply be erased. Missing paths do not establish independence. Catalogue retains additional comparisons including draft and model arguments.",
  ],
  [
    "Implications and origins",
    "Implications distinguish a property of the same cardinal, smaller witnesses and properties true inside a rank. Origins arrows go from an inspiration or earlier rule to its descendant. A strengthening can imply its parent in the opposite direction.",
  ],
  [
    "Evidence and coverage",
    "A selection of the project's work as of 30 December 2026. It cites {notes} notes. Each has a page on this site. The last lines of the page say who wrote the text, when it was copied and what was changed. A note without a page is marked as not yet published. The atlas summarizes what the drafts and Lean notes report. It does not independently certify them. Reviewer identity and model diversity are shown only when recorded. No human-plus-AI review is inferred. External references open separately.",
  ],
];
export const guideSources = ["archive", "guide", "intro", "rw", "jumps"];
