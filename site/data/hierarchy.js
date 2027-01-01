// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file hierarchy.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: the link to the diagram file became a source entry.
// Corrected 2026-12-31 by Claude (claude-opus-5-6): the Lean result of F named at the landmark Diagonal Mahlo.
// Corrected 2027-01-01 by Claude (claude-opus-5-6): the order of the rows pcram, tp and pcwc, and the source of W(ρ), after reviews/2026-12-31-claude-definitions-check-4.md.
import { archive } from "./archive.js";
// Family order is a reading order. Only the labelled edges assert consequences.
export const reading = {
  vWoodin: ["Dimopoulos · §§2–3", "https://arxiv.org/pdf/1710.05743#page=7"],
  extraCorrect: [
    "Tsaprounis · C⁽ⁿ⁾-extendibles, p. 4",
    "https://myria.math.aegean.gr/~ktsap/cnext.pdf#page=4",
  ],
  remarkable: [
    "Schindler · Remarkable cardinals, p. 5",
    "https://ivv5hpp.uni-muenster.de/u/rds/bulletin.pdf#page=5",
  ],
  martin: [
    "Martin · Theorems 6.2.6–9",
    "https://www.math.ucla.edu/~dam/booketc/D.A._Martin%2C_Determinacy_of_Infinitely_Long_Games.pdf#page=341",
  ],
  mitchellMax: ["Mitchell order · Prop. 3.2", "https://arxiv.org/pdf/1808.06390#page=10"],
  finite: ["Baumgartner via Friedman · 2.1–3, 2.6", "https://arxiv.org/pdf/math/9811187#page=15"],
  linear: [
    "Friedman · Subtle cardinals, p. 14",
    "https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/subtlecardinals-1tod0i8.pdf#page=14",
  ],
  partitions: [
    "Jech · Partition properties, §17",
    "https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/17-large_cardinals.pdf#page=21",
  ],
  virtual: ["Wilson · Remarkable cardinals", "https://arxiv.org/pdf/1807.02207"],
  uplifting: ["Hamkins & Johnstone · Strongly uplifting cardinals", "https://arxiv.org/pdf/1403.2788"],
  sharp: [
    "Jech · Large cardinals and L",
    "https://fa.ewi.tudelft.nl/~hart/onderwijs/set_theory/Jech/18-large_cardinals_and_L.pdf",
  ],
  partition: ["Jackson et al. · Jónsson and Rowbottom", "https://arxiv.org/pdf/1304.2323"],
  rv: ["Real-valued measurability · §5", "https://arxiv.org/pdf/2504.13708#page=25"],
  shrewdEq: ["Lücke · Strong unfoldability and shrewdness", "https://arxiv.org/abs/2107.12722"],
  wcNote: ["Weak compactness and Mahlo reflection", "https://arxiv.org/pdf/1111.0462"],
  rank: ["Dimonte · I0 and rank-into-rank axioms", "https://arxiv.org/pdf/1707.02613"],
  iterable: ["Andretta & Dimonte · Iterability above I3", "https://arxiv.org/pdf/1712.03877"],
  choice: [
    "Bagaria · Large cardinals beyond Choice",
    "https://events.math.unipd.it/aila2017/sites/default/files/BAGARIA.pdf",
  ],
  wa: ["Cantor’s Attic · Wholeness axioms", "https://neugierde.github.io/cantors-attic/I4"],
  correct: ["Bagaria · C⁽ⁿ⁾-cardinals", "https://arxiv.org/pdf/1908.09664"],
  compact: ["Karagila · Higher compactness", "https://karagila.org/files/LC-2025.pdf#page=33"],
  heights: [
    "Between strong and superstrong",
    "https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/between-strong-and-superstrong/7A8304A4D0C481D2DC4FB1B5FE1FDCD2",
  ],
  shelah: ["Shelah cardinal · Definition", "https://en.wikipedia.org/wiki/Shelah_cardinal"],
  mitchell: ["Mitchell order · Introduction", "https://arxiv.org/pdf/1609.07645"],
  ramsey: ["Gitman · Ramsey-like cardinals", "https://arxiv.org/pdf/0801.4723#page=3"],
  erdos: [
    "Erdős cardinals and indiscernibles",
    "https://mathoverflow.net/questions/179661/erd%C5%91s-cardinals-and-ineffable-cardinals",
  ],
  subtle: [
    "Friedman · Subtle cardinals and linear orderings",
    "https://www.sciencedirect.com/science/article/pii/S0168007200000191",
  ],
  shrewd: [
    "Lücke · Structural reflection and shrewd cardinals",
    "https://arxiv.org/pdf/2101.04552#page=3",
  ],
  unfold: ["Unfoldability · Model embeddings", "https://arxiv.org/pdf/1506.03364#page=20"],
  wilson: ["Wilson · Weak Vopěnka and Ord is Woodin", "https://arxiv.org/pdf/1907.00284"],
};
export function expand(base) {
  const known = Object.fromEntries(base.map((r) => [r.id, r]));
  const rows = [];
  let family;
  const group = (id) => {
    family = id;
  };
  const put = (id, name, hint, definition, reflection, refs, links = [], side = false) => {
    const row = known[id]
      ? { ...known[id], links: [...known[id].links] }
      : { id, name, hint, definition, reflection, refs, links };
    rows.push({ ...row, family: family || id, side });
  };
  const add = (id, ...links) => rows.find((x) => x.id === id).links.push(...links);
  const many = (id, plural, one, refs, comment = "", links = [], side = false) => {
    put(
      id,
      "Class-many " + plural,
      "unbounded",
      "For every ordinal α there is a cardinal κ above α in the ambient universe that is " + one[1] +
        ".",
      "No set bounds the witnesses. A rank Vδ with unboundedly many such cardinals internally gives a model of the class assertion. The same witnesses are bounded in V." +
        (comment ? " " + comment : ""),
      refs,
      [[one[0], "one witness"], ...links],
      side,
    );
    rows.at(-1).classMember = one[0];
  };
  const pow = "Write κ₀ = crit(j), κᵢ₊₁ = j(κᵢ), and λ = supᵢ<ω κᵢ. ";
  const global = "Take an elementary j ∶ V → M with transitive target and critical point κ. ";
  const rank = ["rank", "iterable"];
  group("I3");
  put(
    "berkeley",
    "Berkeley",
    "ZF",
    "In the choiceless setting, for every transitive set M containing δ and each α < δ there is an elementary self-map of M with critical point strictly between α and δ.",
    "The targets include far more than rank segments. The critical points must be cofinal in δ for each M. This belongs to the branch without Choice.",
    ["choice"],
    [],
    true,
  );
  put(
    "reinhardt",
    "Reinhardt",
    "ZF",
    "In a class setting without Choice, κ is the critical point of a nontrivial elementary j ∶ V → V.",
    "Full class replacement for the embedding allows iteration along ω. Kunen’s inconsistency rules out this hypothesis with Choice. Compare the weakened language of WA₀.",
    ["choice", "rank"],
    [],
    true,
  );
  put(
    "I0",
    "I0",
    "L(Vλ₊₁)",
    pow + "There is a nontrivial elementary j ∶ L(Vλ₊₁) → L(Vλ₊₁) with critical point below λ.",
    "The constructible universe is built over the entire rank Vλ₊₁. Restrict the map to that fixed rank to recover I1.",
    rank,
    [["I1", "restrict to Vλ₊₁"]],
  );
  put(
    "I1",
    "I1",
    "Vλ₊₁",
    pow + "There is a nontrivial elementary j ∶ Vλ₊₁ → Vλ₊₁ with critical point below λ.",
    "The extra power set lets the map act on subsets of Vλ. I2 follows by the rank-into-rank extender construction.",
    rank,
    [["I2", "derived embedding"], ["I3", "restrict to Vλ"]],
  );
  put(
    "I2",
    "I2",
    "global",
    pow + global + "Require Vλ ⊆ M.",
    "The target has the full rank up to the critical sequence limit. Since j(λ) = λ, restriction gives an elementary self-map of Vλ.",
    rank,
    [["I3", "restrict to Vλ"]],
  );
  put(
    "I3",
    "I3 · Rank into rank",
    "Vλ",
    pow + "There is a nontrivial elementary j ∶ Vλ → Vλ.",
    "The critical sequence remains in this rank term by term. Each finite segment gives access to finite degrees of hugeness. Embedding application motivated the Laver table program.",
    ["rank", "intro"],
    [["hn", "each finite degree"]],
  );
  group("h");
  put(
    "wa0",
    "Wholeness WA₀",
    "LT",
    "Add a nontrivial amenable elementary j ∶ V → V to set theory. Amenability supplies j restricted to each set. Elementarity is for the original language.",
    "Replacement is not extended to formulas involving j. The LT guide cites the same arithmetic reflection benchmark as the finite hugeness scheme, without identifying these theories.",
    ["wa", "guide"],
    [],
    true,
  );
  put(
    "hall",
    "∀ n ≥ 1, ∃ n-huge",
    "one sentence",
    "A single sentence requires for every positive natural n a witness to H(n), using one uniform set coding of finite hugeness.",
    "The quantified n ranges over the model’s own naturals. The scheme below only contains instances indexed by external numerals. Neither formulation requires a single κ to work for all n.",
    ["intro", "rootNote"],
    [["hn", "instantiate each numeral"]],
  );
  put("hn");
  put(
    "hs",
    "All finite n-superstrong",
    "scheme",
    "For each standard n ≥ 1 add a separate axiom S(n) asserting an elementary j ∶ V → M with Vκₙ ⊆ M, where κₙ is the nth critical image.",
    "The archive obtains H(n) ⇒ S(n) and S(n+2) ⇒ H(n). The two schemes reach the same LT benchmark. The shift matters at fixed n.",
    ["rootNote"],
    [["ss", "n = 1"], ["h2", "from S(4)"]],
  );
  put(
    "esr",
    "Sequential Π₁-ESR",
    "scheme",
    "For each positive standard n require increasing ranks λ₀,…,λₙ with parameter-free Π₁ exact structural reflection for that sequence.",
    "Each eligible structure with predicate ranks λ₁,…,λₙ admits an elementary map into it from a structure of the same class with ranks λ₀,…,λₙ₋₁. Universe ranks are the last listed ranks. The archive gives H(n) ⇒ ESR(n) and ESR(n+1) ⇒ H(n).",
    ["rootNote"],
    [["h2", "from ESR(3)"]],
  );
  put(
    "nh",
    "n-huge · fixed n ≥ 4",
    "H(n)",
    global +
      "M contains every κₙ-length sequence of its elements, where κₙ = jⁿ(κ) and n is fixed externally.",
    "At one finite depth the closure length is fixed by the same embedding. Increasing n adds an entire critical image to that demand.",
    ["rootNote", "intro"],
    [["h3", "shorten sequences"]],
  );
  put(
    "h3",
    "3-huge",
    "H(3)",
    global + "M is closed under sequences of length j(j(j(κ))).",
    "This one embedding witnesses 2-hugeness as well. It also yields the third superstrong level by rank closure.",
    ["rootNote"],
    [["h2", "shorter closure"]],
  );
  many("pch2", "2-huge cardinals", ["h2", "2-huge"], ["archive", "intro"]);
  put("h2");
  put("a2");
  many(
    "pch",
    "huge cardinals",
    ["h", "huge"],
    ["archive", "intro"],
    "The 2-huge arrow gives a model of this theory.",
    [],
    true,
  );
  put(
    "rankB",
    "Rank condition B",
    "F · upper",
    "There are inaccessibles κ < λ < α < ν < β and elementary u ∶ Vα → Vβ with critical point κ, u(κ) = λ, u(λ) = ν and sup u″λ < α. The target must also satisfy E(κ,λ,ν) of §7.",
    "Inside Vβ, E supplies elementary maps with those images on cofinally high inaccessible source ranks below ν, agreeing on Vλ. The F paper places B between huge and almost 2-huge via rank models.",
    ["almost", "joint"],
    [["h", "rank model · draft"]],
  );
  put(
    "superh",
    "Superhuge",
    "all targets",
    "For every ordinal θ there is a huge embedding with the same critical point κ and j(κ) > θ.",
    "The first image varies without bound. Closure then gives λ-supercompactness of κ for each λ. Filed with hugeness without a claimed comparison to B.",
    ["intro", "compact"],
    [["h", "any witness"], ["s", "all lengths"]],
    true,
  );
  put("h");
  put(
    "tplus",
    "T⁺ · Unbounded targets",
    "F · lower",
    "For arbitrarily high p there are arbitrarily high inaccessible q and a single graph elementary from Vq to Vd for arbitrarily high extendible d, with critical point p sent to q.",
    "Hold p, q and the graph fixed as d varies. The F draft derives a proper class of super almost huge cardinals from this. Its comparison to huge remains open.",
    ["columns"],
    [["sah", "class-many · draft"]],
    true,
  );
  put(
    "sah",
    "Super almost huge",
    "all targets",
    "There are almost huge embeddings with fixed critical point κ and arbitrarily large images of κ.",
    "For any requested length θ choose j(κ) > θ. Closure below j(κ) gives the θ-sequences needed for supercompactness.",
    ["columns", "compact"],
    [["ah", "any witness"], ["s", "all lengths"]],
    true,
  );
  put("ah");
  add("a2", ["rankB", "rank model · draft"]);
  group("v");
  many(
    "pcv",
    "Vopěnkas",
    ["v", "Vopěnka"],
    ["vp", "gw"],
    "GW uses finite intervals instead of demanding an unbounded class.",
    [["vv", "choose two"]],
  );
  put(
    "nv",
    "n Vopěnkas · n ≥ 3",
    "GW",
    "There are at least n distinct Vopěnka cardinals for a fixed finite n.",
    "Cut at the largest to get a rank model with the preceding n − 1. The greedy-words draft uses n for the upper argument and proposes consistency of n − 1 as the reverse bound.",
    ["gw"],
    [["vv", "choose two"]],
  );
  put("vv");
  put("v");
  group("e");
  put(
    "vps",
    "Vopěnka scheme",
    "definable",
    "Every definable proper class of structures in a common set-sized language contains distinct structures with an elementary embedding from one into the other. Allow set parameters.",
    "This first-order scheme ranges over formulas. In the C⁽ⁿ⁾ hierarchy it corresponds to having C⁽ⁿ⁾-extendibles at every standard finite complexity.",
    ["correct", "vp"],
    [["pce", "unbounded witnesses"], ["ce", "fixed complexity"]],
  );
  put(
    "ce",
    "C⁽ⁿ⁾-extendible · n ≥ 2",
    "correct ranks",
    "For fixed n and every λ > κ, some elementary j ∶ Vλ → Vθ with critical point κ has j(κ) > λ and V[j(κ)] ≺Σₙ V.",
    "The image rank must give correct answers to Σₙ questions with its parameters. For n = 1 the condition is automatic for extendible κ.",
    ["correct"],
    [["e", "drop correctness"]],
  );
  many("pce", "extendibles", ["e", "extendible"], ["vp", "correct"]);
  put("e");
  add("v", ["vps", "scheme in Vκ"], ["pce", "in Vκ"]);
  group("s");
  many("pcs", "supercompacts", ["s", "supercompact"], ["sep", "compact"]);
  put("s");
  put(
    "wksp",
    "W(ρ) · ZF",
    "UNF",
    "For each η < ρ < γ and a ∈ Vγ there is γ₀ < ρ, a₀ ∈ Vγ₀ and an elementary i ∶ V(γ₀+1) → V(γ+1) with η < crit(i), i(crit(i)) = ρ and i(a₀) = a. Here ρ is an uncountable cardinal.",
    "The UNF two-collapse argument starts from four such weakly supercompact cardinals without Choice. The notion is that of Bagaria, Koellner and Woodin. The project adds the lower bound η on the critical point, which by a short draft argument costs nothing.",
    ["squares", "jumps"],
    [],
    true,
  );
  put(
    "jn",
    "Definably Jónsson · J(n)",
    "UNF",
    "In the alternative of the UNF draft, GCH holds up to ℵₙ₋₁ and square fails at ℵ₂ through ℵₙ. Short sequences admit common classifications on ω-clubs for prescribed definable colorings. See §1 for the two simultaneous tests.",
    "The draft proposes reflection for a disjunction with a supercompact. It does not eliminate this alternative.",
    ["jonssonNote", "jumps"],
    [],
    true,
  );
  put(
    "sc",
    "Strongly compact",
    "side branch",
    "An uncountable κ such that every κ-complete filter on any set extends to a κ-complete ultrafilter.",
    "Equivalently each Pκ(λ) for λ ≥ κ has a fine κ-complete ultrafilter. The normality required for supercompactness is absent. This branch only asserts the labelled arrows.",
    ["compact"],
    [["m", "same κ"]],
    true,
  );
  add("s", ["sc", "drop normality"]);
  for (const [id, name, normal] of [["ds", "Shared", "normal fine"], ["dp", "Private", "fine"]]) {
    put(
      id,
      name + " · finite degrees",
      "Team Prices",
      "Fix a sufficiently large finite fragment of ZFC. For each standard m ≥ 1 add a separate axiom giving a regular uncountable κ with a " +
        normal + " κ-complete ultrafilter on Pκ(ℶₘ(κ)). Begin at ℶ₀(κ) = κ.",
      "The plotted upper input is Σ₁ soundness of this theory. The fragment is fixed independently of m. The note also compares this input with a single quantified large-cardinal axiom.",
      ["weaker", "price"],
      id === "ds" ? [["dp", "forget normality · common base"]] : [],
      true,
    );
  }
  group("ss");
  many("pcss", "superstrongs", ["ss", "superstrong"], ["archive", "heights"]);
  put(
    "ss",
    "Superstrong",
    "image rank",
    global + "Require V[j(κ)] ⊆ M.",
    "The height is set by the image of the critical point. For any f ∶ κ → κ, j(f)(κ) < j(κ), so this same j works for Shelahness.",
    ["heights", "rootNote"],
    [["sh", "same embedding"]],
  );
  many("pcsh", "Shelah cardinals", ["sh", "Shelah"], ["archive", "shelah"]);
  put(
    "sh",
    "Shelah",
    "function test",
    "For each function f ∶ κ → κ there is an elementary j ∶ V → M with critical point κ and V[j(f)(κ)] ⊆ M.",
    "The embedding may depend on f. Theorem 6.2.8 in Martin gives both Woodinness at κ and a normal measure concentrating on smaller Woodins.",
    ["shelah", "heights", "martin"],
    [["m", "critical point"]],
  );
  group("w");
  put(
    "wlw",
    "Woodin limit of Woodins",
    "limit",
    "δ is Woodin and for each α < δ there is a Woodin γ with α < γ < δ.",
    "In Vδ the smaller Woodins are unbounded. The limit itself being Woodin is an extra requirement beyond a mere limit of Woodins.",
    ["wood", "steel"],
    [["ww", "choose a sequence"]],
  );
  put(
    "swclass",
    "Strong & Woodin classes",
    "UNF",
    "In ZFC there are arbitrarily large strong cardinals and arbitrarily large Woodin cardinals. The two proper classes of witnesses can differ.",
    "This is U in the two-collapse draft. Its proposed Π⁰₂ reflection consequence includes the case of an ω-sequence of Woodins.",
    ["squares", "jumps"],
    [["pcw", "Woodin conjunct"], ["pcstrong", "strong conjunct"]],
  );

  many("pcw", "Woodins", ["w", "Woodin"], ["wood", "squares"], "", [["ww", "choose a sequence"]]);
  add("wlw", ["pcw", "in Vδ"], ["swclass", "in Vδ"]);
  put(
    "wm",
    "ω Woodins + measurable",
    "above",
    "There is an increasing sequence of Woodins with a measurable cardinal strictly above their supremum.",
    "The rank at that measurable sees the sequence. The RW upper argument uses the weaker hypothesis without this top measure.",
    ["steel", "wood"],
    [["ww", "forget the measure"]],
  );
  put("ww");
  put(
    "wf",
    "Every finite Woodin count",
    "scheme",
    "For each standard positive n, add the separate assertion that at least n Woodin cardinals exist.",
    "Any derivation uses finitely many of these axioms. A single internal sequence as in the RW hypothesis is a different demand.",
    ["steel", "rw"],
    [["wn", "fixed instance"]],
  );
  put(
    "wn",
    "n Woodins · fixed n ≥ 2",
    "finite",
    "ZFC with n distinct Woodin cardinals, for one fixed integer n ≥ 2.",
    "Cutting at the largest gives a rank model with the preceding witnesses. The size of the fixed list matters in comparisons with determinacy.",
    ["wood", "rw"],
    [["w", "one witness"]],
  );
  put("w");
  add("ww", ["wf", "finite prefixes"]);
  add("s", ["wlw", "Woodin and limit"]);
  group("strong");
  put(
    "ordW",
    "Ord is Woodin",
    "class theory",
    "For every class A there is a cardinal κ strong for A through all ordinal heights. Use Gödel–Bernays theory with global choice here.",
    "The strongness witnesses preserve A up to the requested height. Wilson connects this to weak and semi-weak Vopěnka. The Boolean matrix draft targets consistency of this class theory.",
    ["wilson", "bm"],
    [["strong", "empty predicate"]],
    true,
  );
  many(
    "pcstrong",
    "strong cardinals",
    ["strong", "strong"],
    ["heights", "wood"],
    "At a Woodin δ the local strength witnesses give this in Vδ.",
  );
  put(
    "strong",
    "Strong",
    "rank inclusion",
    "For every ordinal θ > κ there is an elementary j ∶ V → M with critical point κ, j(κ) > θ and Vθ ⊆ M.",
    "The prescribed height may change the embedding. Strongness for a predicate A adds agreement of j(A) and A below that height.",
    ["sep", "wood", "heights"],
    [["m", "critical point"]],
  );
  add("w", ["pcstrong", "in Vδ"], ["ordW", "in Vδ with all classes"]);
  group("m");
  put(
    "twoMR",
    "Two measurables + Ramsey",
    "LP+",
    "There are two distinct measurable cardinals and a Ramsey cardinal above both.",
    "This is the sufficient hypothesis in the two-grid plus example. The grid count is fixed externally.",
    ["leftmost"],
    [["m", "take a measurable"], ["ram", "take the upper witness"]],
    true,
  );
  const mit =
    "On normal measures over κ, U ◁ W means U belongs to the well-founded ultrapower Ult(V,W). Write o(κ) for the height of this order, the supremum of the individual ranks plus one. ";
  for (
    const [id, cut, next, note] of [
      ["mkp", "κ⁺", "mk", "Here κ⁺ is the successor cardinal of the measurable itself."],
      ["mk", "κ", "mo", "The lower bound now depends on the size of κ."],
      ["mo", "ω", "mn", "Every finite depth is available. No measure of rank ω is demanded."],
      [
        "mn",
        "n",
        "m2",
        "Fix one finite n ≥ 3. The requirement is on one cardinal, not n different measurable cardinals.",
      ],
      [
        "m2",
        "2",
        "m",
        "One measure sees another on κ. In its ultrapower κ is measurable, so measurables are unbounded below κ.",
      ],
    ]
  ) {
    put(id, "Mitchell order ≥ " + cut, "measures", mit + "Require o(κ) ≥ " + cut + ".", note, [
      "mitchell",
      "jumps",
    ], [[next, id === "m2" ? "one measure" : "weaker height"]]);
  }
  many(
    "pcm",
    "measurables",
    ["m", "measurable"],
    ["sep", "jumps"],
    "The UNF drafts consider much higher Mitchell orders as well.",
    [["om", "choose a sequence"]],
  );
  put(
    "om",
    "Infinitely many measurables",
    "ω sequence",
    "There is an increasing ω-sequence of measurable cardinals.",
    "The supremum of the sequence need not itself carry a measure. The individual ultrapowers need not cohere.",
    ["sep", "mitchell"],
    [["nm", "finite prefix"]],
  );
  put(
    "nm",
    "n measurables · n ≥ 2",
    "finite",
    "There are n distinct measurable cardinals for a fixed finite n ≥ 2.",
    "A rank cut at the last measurable retains all the earlier measures. The UNF program studies one axiom per finite n.",
    ["jumps", "sep"],
    [["m", "one witness"]],
  );
  put("m");
  add("m2", ["pcm", "in Vκ"]);
  put(
    "real",
    "Real-valued measurable",
    "probability",
    "An uncountable κ carries a probability measure on all subsets of κ, vanishing on singletons and additive for disjoint families of size below κ.",
    "A normal measure gives a two-valued instance. Allowing real values changes what can be deduced about the cardinal itself.",
    ["rv", "sep"],
    [],
    true,
  );
  add("m", ["real", "two-valued measure"]);
  group("ram");
  const km =
    "A κ-model is a transitive set of size κ containing κ, satisfying ZFC without Power Set (with Collection) and closed under sequences of length < κ. ";
  const preserve =
    "The map has critical point κ and preserves the κ-power set, meaning M and the transitive target have exactly the same subsets of κ.";
  put(
    "superram",
    "Super Ramsey",
    "small models",
    km +
      "Each A ⊆ κ belongs to such an M elementary in H(κ⁺) admitting an elementary embedding into a transitive N.",
    preserve,
    ["ramsey"],
    [["sram", "forget elementarity in H(κ⁺)"]],
  );
  put(
    "sram",
    "Strongly Ramsey",
    "small models",
    km + "Each A ⊆ κ belongs to such an M admitting an elementary embedding into a transitive N.",
    preserve,
    ["ramsey"],
    [["ram", "Ramsey consequence"]],
  );
  many("pcram", "Ramseys", ["ram", "Ramsey"], ["archive", "ramsey"]);
  put(
    "ram",
    "Ramsey",
    "all arities",
    "κ is uncountable. For every two-coloring of the finite subsets of κ there is H of size κ on which the color depends only on the size of the subset.",
    "In the embedding description every A ⊆ κ belongs to a transitive weak κ-model with a suitable κ-powerset preserving embedding and countable completeness condition. Ramseys are limits of ineffables. The least Ramsey is not itself ineffable (Gitman, §3).",
    ["ramsey", "sep"],
    [["wram", "same κ"]],
  );
  put(
    "wram",
    "Weakly Ramsey",
    "small models",
    km +
      "Drop the sequence closure requirement. For each A ⊆ κ find such a weak model M containing A with an elementary embedding into a transitive N.",
    preserve,
    ["ramsey"],
    [["wc", "same κ"]],
    true,
  );
  add("m", ["superram", "same κ and unboundedly below"], ["ram", "class-many in Vκ"]);
  put(
    "rowbottom",
    "Rowbottom",
    "finite subsets",
    "For κ > ℵ₁, for each λ < κ and coloring of the finite subsets of κ into λ, a set H of size κ uses only countably many colors on its finite subsets.",
    "The restriction κ > ℵ₁ excludes a vacuous countable-palette test at ℵ₁. This is a partition property that also makes sense at singular cardinals.",
    ["partitions", "partition"],
    [],
    true,
  );
  put(
    "jonsson",
    "Jónsson",
    "finite subsets",
    "Every coloring of finite subsets of κ into κ colors omits at least one color on the finite subsets of some H of size κ.",
    "Equivalently, every structure of size κ in a countable language admits a proper elementary substructure of the same size. Compare the definability restrictions of J(n).",
    ["partition", "jonssonNote"],
    [],
    true,
  );
  put(
    "zero",
    "0♯ exists",
    "indiscernibles",
    "The real coding the theory of Silver indiscernibles for L exists.",
    "Equivalently there is a nontrivial elementary embedding of L into itself. An ambient measurable yields such a map by restricting its ultrapower embedding to L. This is a statement about an inner model.",
    ["sharp", "guide"],
    [],
    true,
  );
  add("m", ["zero", "restrict to L"]);
  group("erd");
  const erdos =
    "For every club C in κ and every regressive coloring of its nonempty finite subsets, find a subset homogeneous separately at every finite arity, of order type ";
  put(
    "erdalpha",
    "α-Erdős",
    "order type",
    erdos + "α, for a fixed countable ordinal α > ω. Use the least such κ.",
    "Regressive means the color is below the minimum whenever it is positive. Increasing the order type asks for longer sequences of indiscernibles.",
    ["erdos", "subtle"],
    [["erd", "truncate the sequence"]],
  );
  put(
    "erd",
    "ω-Erdős",
    "indiscernibles",
    erdos + "ω. Take the least such κ.",
    "One can obtain ω many good indiscernibles for structures on the rank. Below this level lie the separate finite subtleness and ineffability hierarchies.",
    ["erdos", "subtle"],
    [["ine", "smaller witness"]],
  );
  put(
    "rem",
    "Remarkable",
    "generic maps",
    "For each λ > κ there is α < κ and a generic elementary j ∶ Vα → Vλ with j(crit(j)) = κ.",
    "The two ranks come from the ground universe. The embedding may exist in a set-forcing extension. This virtual version is shown off scale.",
    ["virtual"],
    [],
    true,
  );
  group("ine");
  const lists =
    "For fixed positive n, assign each increasing n-tuple a a subset of min(a). A set is homogeneous if the assignments on all its n-tuples agree below the smaller minimum. ";
  put(
    "usub",
    "All subtle degrees",
    "single axiom",
    "ZFC plus one sentence requiring an n-subtle cardinal for every positive integer n, using a uniform definition.",
    "U quantifies over the model’s own integers. The Rank proof uses (n+1)-subtlety for the order-n board. The witness may depend on n. U also proves the consistency of Tₚ, because an (n+1)-subtle cardinal has n-ineffable cardinals unbounded below it.",
    ["strength", "rankBoard", "finite"],
    [["tsub", "instantiate each numeral"]],
  );
  put(
    "tp",
    "Stationary partitions Tₚ",
    "DD",
    "For each standard n ≥ 2, arbitrarily large regular uncountable κ have a stationary homogeneous set for every two-coloring of increasing n-tuples from κ.",
    "The stationary requirement is stronger than merely asking for size κ. At arity two it recovers ineffability. The DD draft proposes reflection for the whole scheme.",
    ["guide"],
    [["pcine", "arity two"]],
  );
  put(
    "tsub",
    "Finite subtlety scheme",
    "external degrees",
    "T adds to ZFC a separate existence axiom for an n-subtle cardinal for each standard positive integer n.",
    "The paper lower bound is consistency of T over ZFC. Arithmetic Σ₁ soundness of T gives the upper bound for the main Rank family. The stationary Ramsey scheme below is an equivalent presentation across all standard finite degrees.",
    ["strength", "returns", "finite"],
    [["nsub", "fixed instance"]],
  );
  put(
    "srp",
    "Stationary Ramsey scheme",
    "SRP",
    "Over ZFC, for each standard positive integer k add an axiom asserting an infinite cardinal λ where every two-coloring of the k-element subsets has a stationary homogeneous set.",
    "The witnesses may vary. SRP⁺ quantifies over k inside set theory. Tₚ asks for arbitrarily large witnesses for each standard arity. Across all finite degrees the SRP and subtlety schemes imply each other. For the converse to the downward arrow, pass to regular cofinality at arity n+1, then use n-ineffability to get n-subtlety.",
    ["fReduce", "finite"],
    [["ine", "arity two"], ["nine", "arity n+1"]],
  );
  add("tsub", ["srp", "equivalent scheme"]);
  put(
    "nine",
    "n-ineffable",
    "fixed n ≥ 2",
    lists + "For regular uncountable κ, every such list on κ has a stationary homogeneous set.",
    "The tuple arity is fixed before the list is chosen. Compare repeating the ordinary one-place list operation on successively smaller sets.",
    ["subtle", "f"],
    [["nai", "weaken stationarity"]],
  );
  put(
    "nai",
    "n-almost ineffable",
    "fixed n ≥ 2",
    lists + "For regular uncountable κ, require a homogeneous set of size κ.",
    "Here the weakening affects the size requirement on the answer, not the complexity of the input.",
    ["subtle"],
    [["nsub", "restrict to a club"]],
  );
  put(
    "nsub",
    "n-subtle",
    "fixed n ≥ 2",
    lists + "Given any club in a regular uncountable κ, require n+1 homogeneous points of that club.",
    "At n = 1 this becomes the familiar coherent pair. Larger arities belong to the interleaved hierarchy above the one-place tests.",
    ["subtle"],
    [["sub", "one-place specialization"]],
  );
  put(
    "iiter",
    "Iterated ineffability",
    "F · ω·r",
    "For each standard r ≥ 1 require arbitrarily large inaccessible κ positive for ω·r applications of the ineffability operator starting from the nonstationary ideal.",
    "Start with stationary sets. At a successor, each list must admit a homogeneous subset passing the previous stage. At a limit require every earlier stage. The F paper treats the union of the finite-block theories.",
    ["f", "two"],
    [["pcine", "first iteration"]],
    true,
  );
  many("pcine", "ineffables", ["ine", "ineffable"], ["guide", "ineff"]);
  put("ine");
  put(
    "ai",
    "Almost ineffable",
    "unbounded",
    "For every κ-list Aα ⊆ α on a regular uncountable κ, there is a set H of size κ with Aα = Aβ ∩ α whenever α < β are in H.",
    "Agreement is unbounded. Ineffability requires the agreement set to meet every club.",
    ["ineff", "subtle"],
    [["sub", "coherent pair on a club"]],
  );
  put(
    "sub",
    "Subtle",
    "club pairs",
    "For every list Aα ⊆ α on a regular uncountable κ and club C ⊆ κ, some α < β in C satisfy Aα = Aβ ∩ α.",
    "Only two points must agree, but the club may be prescribed. In Vκ there are stationarily many shrewd cardinals.",
    ["shrewd", "subtle"],
    [["shr", "stationarily many in Vκ"]],
  );
  add("ine", ["ai", "stationary implies unbounded"]);
  group("wc");
  put(
    "uplift",
    "Strongly uplifting",
    "predicates",
    "κ is inaccessible and for each A ⊆ κ there are arbitrarily high inaccessible γ and predicates B ⊆ γ with (Vκ,∈,A) elementary in (Vγ,∈,B).",
    "The extension must preserve the prescribed predicate. An earlier commuting-square draft in the DD archive proposes soundness for a proper class of such cardinals.",
    ["uplifting", "guide"],
    [["up", "empty predicate"]],
    true,
  );
  put(
    "up",
    "Uplifting",
    "rank extension",
    "κ is inaccessible and Vκ has arbitrarily large elementary extensions Vγ at inaccessible heights γ.",
    "The inclusion itself preserves every first-order formula with parameters from Vκ.",
    ["uplifting"],
    [["i", "by definition"]],
    true,
  );
  put(
    "shr",
    "Strongly unfoldable",
    "shrewd",
    km +
      "For each such M and arbitrarily high θ there is elementary j ∶ M → N with critical point κ, j(κ) > θ and Vθ ⊆ N, with κ inaccessible and N transitive.",
    "Equivalent to shrewdness. If Φ(A,κ) holds in Vκ₊α with A ⊆ Vκ, it holds with κ replaced by some smaller β and A by A ∩ Vβ in Vβ₊γ for some γ < κ.",
    ["unfold", "shrewd", "shrewdEq"],
    [["unfoldable", "drop rank inclusion"], ["total", "all finite types"]],
  );
  put(
    "unfoldable",
    "Unfoldable",
    "small models",
    km +
      "For inaccessible κ, every κ-model M and every ordinal θ admit an elementary j ∶ M → N to a transitive set with critical point κ and j(κ) > θ.",
    "Compare strong unfoldability, which also asks the target to contain a prescribed rank.",
    ["unfold", "shrewdEq"],
    [["wc", "same κ"]],
    true,
  );
  const indes =
    "Whenever a sentence in the indicated class holds in (Vκ,∈,A) with A ⊆ Vκ, it holds in (Vα,∈,A ∩ Vα) for some α < κ. ";
  put(
    "total",
    "Totally indescribable",
    "all finite types",
    indes + "Allow every finite order and finite quantifier complexity.",
    "One cardinal works for all fixed finite types. A smaller reflecting rank can depend on the predicate and sentence.",
    ["shrewd", "subtle", "sep"],
    [["pi", "fixed complexity"]],
  );
  put(
    "pi",
    "Πᵐₙ-indescribable",
    "higher types",
    indes +
      "Fix positive m,n. Allow n alternating blocks beginning universally at type m above first-order variables, followed by a lower-type formula.",
    "For m = 1 the leading variables range over subsets of Vκ. The first universal block alone gives weak compactness at Π¹₁.",
    ["sep", "shrewd"],
    [["wc", "Π¹₁ fragment"]],
  );
  many("pcwc", "weakly compacts", ["wc", "weakly compact"], ["wcNote", "sep"]);
  put(
    "wc",
    "Weakly compact",
    "Π¹₁",
    "An uncountable κ such that every two-coloring of its pairs has a homogeneous set of size κ. Equivalently κ is inaccessible and every κ-tree has a cofinal branch.",
    indes + "Here take Π¹₁ sentences, universal second-order quantification over a first-order matrix.",
    ["sep", "wcNote"],
    [["ma", "stationarily many below"], ["pcma", "in Vκ"]],
  );
  group("ma");
  const d =
    "D(κ,α) requires κ strongly inaccessible and, for every β < α and every club C in κ, some γ ∈ C above β satisfying D(γ,β). ";
  put(
    "diag",
    "Diagonal Mahlo · F",
    "Lean",
    d +
      "Require arbitrarily large κ with D(κ,κ) and unboundedly many γ satisfying D(γ,γ) in every club of κ.",
    "The Lean assertion quantifies over every club in the target model. Lean proves in PA that F implies arithmetic Σ₁ reflection for this ZFC extension, as the sources report.",
    ["mahloNote"],
    [["pcma", "arbitrarily large first stages"], ["hyper", "take a witness"]],
  );
  put(
    "hyper",
    "Diagonal D(κ,κ)",
    "Mahlo stages",
    d + "At the diagonal require D(κ,κ).",
    "Each fixed stage below κ is tested stationarily often. The additional diagonal stationarity at arbitrarily large heights appears in the F result.",
    ["mahloNote"],
    [["iterma", "every earlier fixed stage"]],
  );
  put(
    "iterma",
    "α-Mahlo",
    "iteration",
    d + "Require D(κ,α) for a fixed α ≥ 2 below κ.",
    "Stage zero is inaccessibility, stage one is Mahloness, and stage two gives stationary reflection to Mahlo cardinals. Limit stages collect all earlier tests.",
    ["mahloNote"],
    [["ma", "stage one"]],
  );
  put(
    "mahScheme",
    "Finite Mahlo scheme",
    "MAH",
    "ZFC with one axiom for each standard positive integer n asserting a strongly n-Mahlo cardinal. Start with inaccessible cardinals and iterate the stationary limit condition.",
    "A proof uses finitely many degrees. MAH⁺ instead has a single sentence quantifying over all degrees internally. Con(MAH) concerns the axiom scheme.",
    ["fEq", "fPaths"],
    [["ma", "first degree"]],
  );
  many("pcma", "Mahlos", ["ma", "Mahlo"], ["mahloNote", "wcNote"]);
  put(
    "ma",
    "Mahlo",
    "stationary",
    "A strongly inaccessible κ for which the strongly inaccessible cardinals below κ meet every closed unbounded subset of κ.",
    "Stationarity gives more than unboundedness. Intersect with the club of limit points to find smaller inaccessible limits of inaccessibles.",
    ["sep", "mahloNote"],
    [["limi", "smaller witness"], ["pci", "in Vκ"]],
  );
  put(
    "wma",
    "Weakly Mahlo",
    "regulars",
    "A weakly inaccessible κ with the regular cardinals below κ stationary in κ.",
    "Under GCH, weakly inaccessible cardinals are strongly inaccessible. Intersecting the regulars with the club of limit cardinals then recovers the usual Mahlo test.",
    ["sep", "shrewd"],
    [["weakI", "by definition"]],
  );
  add("ma", ["wma", "regular witnesses"]);
  group("i");
  put(
    "limi",
    "Inaccessible limit",
    "limit",
    "An inaccessible κ with inaccessibles unbounded below it.",
    "Inside Vκ there is a proper class of inaccessibles. Externally the same witnesses form a bounded set.",
    ["sep", "mahloNote"],
    [["pci", "in Vκ"], ["omi", "choose a sequence"]],
  );
  many(
    "pci",
    "inaccessibles",
    ["i", "strongly inaccessible"],
    ["sep", "ext"],
    "An extendible yields this in V.",
    [["omi", "choose a sequence"]],
  );
  put(
    "omi",
    "ω inaccessibles",
    "sequence",
    "There is an increasing ω-sequence of strongly inaccessible cardinals.",
    "A rank cut at the (n+1)st gives a model with n for each fixed positive n. There need not be an inaccessible above the sequence.",
    ["sep"],
    [["ni", "finite prefix"]],
  );
  put(
    "ni",
    "n inaccessibles · n ≥ 2",
    "finite",
    "At least n distinct strongly inaccessible cardinals exist, for a fixed finite n ≥ 2.",
    "The largest supplies a rank model of ZFC containing the preceding n − 1. Two already give consistency of the one-inaccessible theory.",
    ["sep"],
    [["i", "take one"]],
  );
  put("i");
  put(
    "weakI",
    "Weakly inaccessible",
    "regular limit",
    "An uncountable regular limit cardinal. No strong-limit condition is imposed.",
    "Such a κ is strongly inaccessible in L, where GCH holds. Thus the weak and strong existence statements have the same consistency strength.",
    ["sep", "shrewd"],
    [["base", "rank model in L"]],
  );
  add("i", ["weakI", "same κ"]);
  add("e", ["pcss", "in V"]);
  group(null);
  put("base");
  put(
    "atr",
    "ATR₀",
    "transfinite recursion",
    "The subsystem of second-order arithmetic with arithmetical transfinite recursion along coded well-orders, over RCA₀.",
    "One builds a set in stages using an arithmetic rule that can inspect earlier stages. The finite Kruskal statement implies 1-consistency for this system.",
    ["bekl", "fTrees"],
    [["pa", "arithmetical induction"]],
  );
  put(
    "aca",
    "ACA · full induction",
    "arithmetical comprehension",
    "Arithmetical comprehension with induction for every formula of second-order arithmetic.",
    "ACA₀ restricts induction. The transfinite worm theorem uses the full-induction system. The reversal runs through arithmetic with a truth predicate.",
    ["worms", "wormsRev"],
    [["pa", "first-order part includes PA"]],
  );
  put("pa");
  put(
    "is1",
    "IΣ₁",
    "restricted induction",
    "First-order arithmetic with induction restricted to Σ₁ formulas, allowing parameters.",
    "The binary worm comparison uses reflection for this fragment. The positive braid result separates constant from quadratic bounds for proofs in this fragment.",
    ["wormsRev", "braids"],
  );
  add("base", ["atr", "interpret recursion on ω"], ["aca", "interpret sets of naturals"]);
  add("pa", ["is1", "restrict induction"]);
  for (const [from, to] of archive.pairs) {
    const r = rows.find((r) => r.id === from);
    if (!r.refs.includes("archive")) r.refs = [...r.refs, "archive"];
    r.links = r.links.filter(([id, label]) => id !== to || !label.includes("in Vκ"));
    r.links.push([to, "class-many in Vκ"]);
  }
  add("e", ["ss", "proper class in V"]);
  add("diag", ["ma", "proper class in V"]);
  add("tp", ["ine", "proper class in V"]);
  add("swclass", ["w", "proper class in V"], ["strong", "proper class in V"]);
  add("pcs", ["w", "proper class in V"]);
  add("pcstrong", ["m", "proper class in V"]);
  add("pcine", ["wc", "proper class in V"]);
  add("m", ["sram", "same κ"]);
  add("ram", ["ine", "unbounded below κ"]);
  add("h2", ["pch", "in Vκ"]);
  add("h3", ["pch2", "in Vκ"]);
  add("e", ["pcs", "in Vκ"]);
  add("s", ["pcss", "in Vκ"]);
  add("ss", ["pcsh", "in Vκ"]);
  add("sh", ["pcw", "in Vκ"]);
  add("m", ["pcram", "in Vκ"]);
  add("I0", ["I3", "restrict twice"]);
  add("total", ["wc", "Π¹₁ fragment"]);
  add("limi", ["i", "by definition"]);
  return rows;
}
