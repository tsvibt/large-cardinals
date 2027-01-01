// Provenance: ported 2026-12-31 into the public repository from the project's local atlas, file literature.js.
// Written: 30-31 December 2026 by OpenAI Codex (GPT model). Ported by Claude (claude-opus-5-6).
// Changes at the port: none in the content.
// Changed on 2027-01-01 by Claude (claude-opus-5-6): US has no bar on the map any more, because its printed form has an
// elementary proof. The record of US gives the argument.
// These are reports of specific versions. No rule in implications.js comes from a paper pin.
const osu = "https://u.osu.edu/friedman.8/files/";
const fom = "https://fomarchive.ugent.be/";
const arxiv = "https://arxiv.org/pdf/";
const treePaper = osu + "2014/01/FinTreNec98-1ia73bv.pdf#page=";
const ndPaper = arxiv + "2610.06106#page=";
export const literatureReferences = {
  treeRule: ["Friedman · A2.1′ and A2.2′", treePaper + "9"],
  treeUpper: ["Theorem C.12", treePaper + "34"],
  treeHeight: ["Lemma D.15", treePaper + "49"],
  treeLower: ["D.22–25 · reversal", treePaper + "53"],
  ffRec: ["Annals · Lemmas 5.2–3", arxiv + "math/9811187#page=35"],
  graphSel: [
    "Friedman · §4, II and B",
    "https://cpb-us-w2.wpmucdn.com/u.osu.edu/dist/1/1952/files/2014/01/AppLCtoGT97-1ogyghd.pdf",
  ],
  capped: ["Williamson · §§5–6", "https://doi.org/10.4310/joc.2019.v10.n3.a6"],
  valleys: ["Friedman · FOM 402, §§1–2", fom + "2010-March/014468.html"],
  towers: ["Friedman · FOM 409, §§3–4, 6", fom + "2010-April/014526.html"],
  richness: ["Friedman · 20 April, §§1–4", osu + "2014/01/CMI_ExplicPi01042018-2ilxsqy.pdf#page=4"],
  fuis: ["Friedman · 29 April, §4", osu + "2014/01/CMIstatus042918-1qbagkz.pdf#page=5"],
  copies: ["Friedman · Proposition C", osu + "2014/01/Pi01013006-2gf3fze.pdf#page=3"],
  finkel: ["Finkel · 2019 article", "https://doi.org/10.1142/S012905411950014X"],
  mortality: ["Finkel · slides 29–30", "https://webusers.imj-prg.fr/~olivier.finkel/talks/EXPOSE-TAMC-2017.pdf#page=29"],
  ndPeriod: ["Aguilera & Iannella · §5", ndPaper + "10"],
  ndProjection: ["Projection · Theorem 3.1", ndPaper + "4"],
  periodOrder: ["Volynkin · question", "https://mathoverflow.net/questions/519793/are-there-any-unprovability-results-for-inequality-between-laver-table-periods"],
  kojman: ["Kojman & Shelah · 2(3)", "https://shelah.logic.at/files/180814/649.pdf#page=1"],
  palette: ["Kojman et al. · 2.18", "https://formal.hknu.ac.kr/Publi/ackermann_ramsey.pdf"],
  dreams: ["Shelah · Logical Dreams", "https://doi.org/10.1090/S0273-0979-03-00981-9"],
  terms: ["Taranovsky · §§8.1, 8.3", "https://taranovsky.github.io/OrdinalNotation.html"],
  wild: ["Friedman · FOM 364, §3", fom + "2009-September/014016.html"],
  sections: ["Friedman · FOM 367, §4", fom + "2009-October/014119.html"],
  sectionsFix: ["Correction · FOM 368", fom + "2009-October/014123.html"],
  chains: ["Friedman · FOM 372, §6", fom + "2009-November/014188.html"],
  greedy: ["Friedman · FOM 379, §3", fom + "2009-December/014271.html"],
  superseded: ["Replacement · FOM 382", fom + "2009-December/014275.html"],
  downClique: ["Friedman · FOM 385", fom + "2010-January/014281.html"],
  pointed: ["Friedman · §3.3, Q", osu + "2023/06/TangIncUpdate062623.pdf#page=9"],
  cheng: ["Cheng · 2025c reference", arxiv + "2609.22797#page=27"],
  huLT: ["Hu · Theorems A–B, v1", "https://hexagonmath.org/pdf/2612.03816v1#page=2"],
  djLT: ["Dougherty & Jech · 4.4", arxiv + "math/9209202#page=14"],
  biane: ["Biane · §§7.2–8", "https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=18"],
  multiLT: ["Van Name · 10.9–15", arxiv + "1812.02761#page=131"],
  matrixLT: ["Van Name · §§6.1–2", arxiv + "1812.02761#page=80"],
  annalsFF: ["Friedman · Annals 1998", "https://annals.math.princeton.edu/articles/13028"],
  ffBD: ["Propositions B & D", arxiv + "math/9811187#page=6"],
  ffUp: ["Theorem 4.18", arxiv + "math/9811187#page=34"],
  ffLo: ["Theorem 5.91", arxiv + "math/9811187#page=90"],
  fic24: ["Friedman · Finite Invariant Choice, §§2–3", osu + "2024/09/TangibleFin080824.pdf"],
  fic23: ["Friedman · Finite Tangible Incompleteness, §§3–5", osu + "2023/12/TangIncFin121323.pdf"],
  fic26: ["Invariant Maximality Reversals · ch. 4", osu + "2026/11/TangIncCh4112726.pdf"],
  fic25: ["Later chapter outline", osu + "2025/03/TangIncFinite030425.pdf"],
  fIndex: [
    "Author’s manuscript list",
    "https://u.osu.edu/friedman.8/foundational-adventures/downloadable-manuscripts/",
  ],
  fReduce: ["Friedman · 3.2–5", osu + "2014/01/FIiniteSeqInc062214a-v9w7q4.pdf#page=3"],
  fThread: ["Friedman · FOM 386", fom + "2010-January/014282.html"],
  fBasis: ["Friedman · FOM 653, §§1, 4", fom + "2016-February/019495.html"],
  fBasisAgain: ["FOM 656 · §4", fom + "2016-February/019510.html"],
  fGames: ["Friedman · FOM 433, §5", fom + "2010-June/014848.html"],
  fKernel: ["Friedman · Kernel theorems, §2", osu + "2014/01/KernStruThm100910-1lu0b8v.pdf#page=6"],
  fEq: ["Friedman · Prop. A, 1.12–14", osu + "2014/01/Pi01120905-1dzbx5f.pdf#page=4"],
  fPaths: ["Friedman · FOM 258, §§1 & 3", fom + "2005-November/009395.html"],
  fFix: ["Correction notice · FOM 259", fom + "2005-November/009402.html"],
  fBrt: ["Friedman · FOM 145", fom + "2002-April/005410.html"],
  fSeq: ["Friedman · §§5–6", osu + "2014/01/LongFinSeq98-2f0wmq3.pdf"],
  fWords: ["Friedman · FOM 19", fom + "1998-July/001921.html"],
  fTrees: ["Friedman · slides 21–23", osu + "2014/01/ConIncompAmst051010-yjlo1h.pdf#page=21"],
  hydra: [
    "Hamano & Okada · p. 3",
    "https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/0912-7.pdf#page=3",
  ],
  bekl: ["Beklemishev · pp. 35–36", "https://homepage.mi-ras.ru/~bekl/Papers/goedel-en.pdf#page=35"],
  ram3: ["Pelupessy · Theorems 1–9", arxiv + "1603.06695#page=2"],
  phPaper: ["Freund · Paris–Harrington", arxiv + "1601.08185"],
  good: ["Rathjen · §2", arxiv + "1405.4484#page=6"],
  worms: ["Fernández-Duque et al. · Def. 4", arxiv + "2112.07473#page=4"],
  wormsRev: ["Worm battles · 7–9", arxiv + "2112.07473#page=10"],
  braids: ["Carlucci, Dehornoy & Weiermann · §3", arxiv + "0711.3785#page=12"],
  braidPub: ["Unprovability results involving braids", "https://arxiv.org/abs/0711.3785"],
};

export const statusLabels = {
  published: "Published",
  claim: "Claimed proof",
  announced: "Announcement",
  conjecture: "Conjecture",
  question: "Question",
  issue: "Issue in text",
};
export const statusMarks = {
  published: "◆",
  claim: "▧",
  announced: "△",
  conjecture: "?",
  question: "◇",
  issue: "!",
};
export const literature = [], literatureOrigins = [];
// Each card has one primary report. A more ambitious conjecture or an earlier
// theorem can have a different status without changing the plotted result.
function entry(
  topic,
  id,
  name,
  shape,
  status,
  by,
  source,
  summary,
  statement,
  range,
  from,
  origin,
  extra,
) {
  const ranges = range ? [{ kind: "paper", ...range, refs: [...new Set([source, ...range.refs])] }] : [];
  literature.push({ topic, id, name, shape, status, by, source, summary, statement, ranges, extra });
  literatureOrigins.push([from, id, topic, origin, source]);
}

// A reading order for the expanded review, independent of topic and proof status.
export const reviewGroups = [
  ["Five comparisons", ["GT", "FR", "K4", "SR", "IX"]],
  ["Variants and benchmarks", ["TD", "WS", "KS", "ZM", "ND", "L2"]],
  ["Checks of the printed rules", ["WA", "IS", "LC", "EG", "DC", "U3", "PQ"]],
];
export const reviewIds = new Set(reviewGroups.flatMap(([, ids]) => ids));
export const projectVariants = ["DS", "CD"];

function band(top, bottom, tag, label, upper, lower, audit, ...refs) {
  return { top, bottom, tag, label, upper, lower, audit, refs };
}
function equivalence(id, tag, label, upper, lower, audit, ...refs) {
  return { ...band(id, id, tag, label, upper, lower, audit, ...refs), exact: true };
}
const laver = "Laver tables";
const tables = "Use the left-distributive table on 1,…,2ⁿ with x ∗ 1 the cyclic successor. ";
entry(
  laver,
  "LT",
  "Laver periods",
  "circle",
  "claim",
  "Boyang Hu · 2026 · Hexagon v1",
  "huLT",
  "How long can the first row take to repeat? The status here describes Hu’s proposed calibration.",
  tables + "For each k there is a level n ≥ 1 where the least period of row 1 is at least 2ᵏ.",
  equivalence(
    "hn",
    "R₁",
    "Uniform Σ₁ reflection · over PA",
    "Hu’s Theorem A derives LT from uniform arithmetic Σ₁ reflection for Tᴴ, the scheme adding one n-huge existence axiom per standard positive n.",
    "The proposed converse gives the same reflection for Tᴴ, ZF + WA₀ and ZFC + WA₀. Mere consistency of Tᴴ is weaker in this comparison.",
    "Preprint claim. Theorem B also gives eventual bounds on provably total computations via the first level reaching 2ᵏ. No independent verification here.",
    "guide",
    "intro",
  ),
  "Embedding application",
  "Application of rank embeddings gives left distributivity. Passing to finite quotients turns the problem into period growth.",
  {
    status: "published",
    title: "Earlier sufficient hypothesis",
    text:
      "Laver’s rank-into-rank hypothesis I3 suffices. Dougherty and Jech relate the period question to freeness and obtain a primitive recursive arithmetic obstruction. These results have separate sources from the 2026 reversal.",
    refs: ["djLT", "biane"],
  },
);
entry(
  laver,
  "LD",
  "No vanishing LD word",
  "hex",
  "published",
  "Dougherty & Jech · 1997 · Theorem 4.4",
  "djLT",
  "Every one-generator term survives in at least one finite quotient. This is another test for LT.",
  tables +
    "For every fully bracketed word w built from 1 and ∗, some n has w ≠ 2ⁿ in the level-n table. The paper writes that last element as 0. It even suffices to test u₀ = 1, uᵢ₊₁ = 1 ∗ uᵢ.",
  band(
    "I3",
    null,
    "",
    "I3 suffices · equivalent to LT in PRA",
    "Rank into rank gives the classical period result, hence the finite term test.",
    "",
    "Theorem 4.4 (vi)–(viii) gives the algebraic equivalence in PRA. Freeness refers to the subalgebra generated by 1 in the limit. See LT for the stronger preprint calibration.",
    "biane",
  ),
  "LT",
  "The first row detects nonzero values of all left-distributive words. Counting this as a second independent lower bound would duplicate LT.",
);
entry(
  laver,
  "LF",
  "Where does the period mass go?",
  "wave",
  "question",
  "Philippe Biane · 2019 · §8",
  "biane",
  "A typical row can behave quite differently from row 1. Is the limiting mass on finite periods one?",
  tables +
    "For every positive integer d, does some K work for all sufficiently large n so that at most 2ⁿ/d rows have period greater than 2ᴷ? Each count is a finite experiment.",
  null,
  "LT",
  "Sample all rows at one level instead of fixing a row while increasing the level.",
  {
    status: "published",
    title: "What Proposition 8.1 gives",
    text:
      "Each individual period frequency converges. The question is a finite-count reformulation of the suggested total-mass assertion, using these limits. Pointwise convergence alone allows mass to escape.",
    refs: ["biane"],
  },
);
const signed =
  "In Van Name’s multigenerator table, Mₙ(x,y,ℓ) records the input position copied into output slot ℓ when multiplying words of lengths x,y. Negative means left and positive means right. ";
entry(
  laver,
  "ST",
  "Sierpiński support",
  "tri",
  "conjecture",
  "Joseph Van Name · Conjecture 10.9",
  "multiLT",
  "Can binary digits predict which letters may be copied by multigenerator multiplication?",
  signed +
    "Take 1 ≤ x,y ≤ 2ⁿ and 1 ≤ ℓ ≤ x ∗ y. Put m = Mₙ(x,y,ℓ), a = x ∗ m if m > 0 and a = −m otherwise. Every 1-bit of a−1 should be a 1-bit of ℓ−1. Here ∗ acts on lengths in the classical table.",
  null,
  "LD",
  "Track the provenance of individual letters through the finite multiplication recursion.",
  {
    status: "conjecture",
    title: "How to test it",
    text:
      "This bit condition unwinds Definition 10.8 with indices starting at 1. Using Proposition 6.3, the atlas check found no exception in 15,792,204 output slots across levels 0–8. This finite check leaves the conjecture open here.",
    refs: ["matrixLT", "multiLT"],
  },
);
entry(
  laver,
  "FM",
  "Powers in the final matrix",
  "square",
  "conjecture",
  "Joseph Van Name · Conjecture 10.10",
  "multiLT",
  "A second test on multigenerator tables concerns the magnitude of a signed index.",
  signed +
    "Let pₖ(x) be row x’s period at level k and Fₖ(x,y) = Mₖ(x,pₖ(x),y), the paper’s FM⁻. For k = 2ⁿ and 0 ≤ i,j ≤ k, is |Fₖ(2ⁱ,2ʲ)| always a power of two?",
  null,
  "ST",
  "Use the last column of a full row period to form the final matrix.",
  {
    status: "conjecture",
    title: "Check the quantifiers",
    text:
      "The author reports data through k = 48. A separate atlas check passed all 119 indicated pairs at k = 1, 2, 4, 8. Nearby SEₙ and EPₙ have different clauses. Propositions 10.13 and 10.15 discuss failures under rank into rank for those patterns, so their extrapolation is hazardous.",
    refs: ["matrixLT", "multiLT"],
  },
);

entry(
  laver, "ND", "First-row periods at arbitrary sizes", "circle", "conjecture",
  "Aguilera & Iannella · 2026 · §5", "ndPeriod",
  "Unbounded growth, growth to infinity and infinite recurrence are different tests. The last two conflict as printed.",
  "For any N ≥ 2 use cyclic successor a ∗ 1 and define a ∗ (b+1) = (a ∗ b) ∗ (a ∗ 1) for b < N. Let τ(N) be the first position where row 1 hits N. Conjecture 1 asks for a PA proof that τ(N) tends to infinity. Conjecture 2 includes infinitely many N with τ(N) = a for each a ≥ 2.",
  null, "LT",
  "Allow all sizes in the finite recursion. On multiples of a power of two the projection to that dyadic table still exists.",
  {
    status: "issue", title: "An alternative equivalent to LT",
    text: "Infinite recurrence at 2 rules out the asserted limit. A separate reformulation of LT asks whether, for each b, some d ≥ 1 makes τ(N) ≥ b on all multiples of 2ᵈ. Reduction modulo 2ᵈ takes a top hit to a top hit, so the large row cannot hit earlier. Conversely take N = 2ᵈ. This argument gives no new strength.",
    refs: ["ndPeriod", "ndProjection", "reviewOther"],
  },
);
entry(
  laver, "L2", "Periods of rows one and two", "tri", "question",
  "Volynkin · MathOverflow", "periodOrder",
  "One bad table would refute the inequality. Unbounded first-row periods alone give no comparison.",
  tables + "For every n ≥ 1, is the least period of row 1 at most that of row 2?",
  null, "LT", "Compare two rows at the same level. No large-cardinal lower bound was located for this law.",
);

const functions = "Finite functions";
const annals = "Harvey Friedman · 1998 · Annals of Mathematics";
const ffStart =
  "For k,p ≥ 1 and all sufficiently large n put X = {0,…,n−1}ᵏ. Assign every A ⊆ X a map U(A) ∶ A → A. ";
const ffEnd =
  " Find A containing Eᵏ for |E| = p with at most kᵏ distinct values U(A)(z) on Eᵏ satisfying max U(A)(z) < min z.";
const fb = () =>
  band(
    "usub",
    "tsub",
    "Con",
    "Uniform axiom above · scheme below",
    "Theorem 4.18 uses ZFC with one sentence asserting a k-subtle cardinal for every positive integer k.",
    "Theorem 5.91 gives, over ZFC, consistency of the scheme T with separate k-subtle existence axioms. It applies to all forms A–D.",
    "The published interval leaves room between consistency and uniform reflection. The base for the stated lower implication is ZFC.",
    "annalsFF",
    "ffUp",
    "ffLo",
  );
const ffConj = {
  status: "conjecture",
  title: "Stronger reversal · p. 809",
  text:
    "Friedman conjectures equivalence with 1-consistency of T. That is a stronger conclusion than Con(T). The conjecture is dated to this paper.",
  refs: ["ffBD"],
};
entry(
  functions,
  "FB",
  "Few regressive values",
  "square",
  "published",
  annals,
  "ffBD",
  "Adding a point must preserve the old map or force a drop higher up. The bound on small outputs is independent of the grid size.",
  ffStart +
    "When x is added, either the new map extends U(A) or some old y with max y > max x has max U(A)(y) > max U(A ∪ {x})(y)." +
    ffEnd + " Proposition B also gives a version using lexicographic comparisons for both drops.",
  fb(),
  "tsub",
  "Subtlety supplies indiscernibles for completions of finite function systems. Proposition B is the finite companion to A.",
  ffConj,
);
entry(
  functions,
  "FD",
  "Two orders for the drops",
  "hex2",
  "published",
  annals,
  "ffBD",
  "The input comparison and the output comparison can be chosen independently.",
  ffStart +
    "Choose strict partial orders <₁,<₂ on X such that coordinatewise a ≤ b precludes b <ᵢ a. Adding x must extend U(A) or give an old y with x <₁ y and U(A ∪ {x})(y) <₂ U(A)(y)." +
    ffEnd,
  fb(),
  "FB",
  "Proposition D replaces the two maximum comparisons in B by separate upward orders. It is the finite companion to C.",
  ffConj,
);

const insertions = "Insertion and selection";
const insert =
  "For k,p ≥ 1 find n. Use k-subsets of {0,…,n−1}, ordered by the largest differing element, with a separate root ordered last. Start at the root. An arbitrary table proposes a parent for each new vertex x given a tree of earlier vertices. Choose an increasing subsequence to insert. For x take the earliest proposal across all subtrees preserving the root and every retained parent edge, including the whole tree. For every table we must be able to insert all k-subsets of some p-set E, possibly with extra vertices. ";
const treeAuthor = "Harvey Friedman · March 1998 · Finite Trees";
entry(
  insertions, "GT", "Greedy trees · common ancestors", "hex", "claim",
  treeAuthor + " · A2.2′", "treeRule",
  "The selected vertices must agree on all ancestors lying entirely below them. The draft’s reversal has a gap in D.22.",
  insert + "For each selected x record all nonroot ancestors y with max y < min x. These sets must be identical. Equal depths may also be requested.",
  {
    ...band(
      "usub", "tsub", "Con", "Finite subtlety · disputed lower step",
      "C.12 gives A2.2′ from the single axiom asserting all finite degrees of subtlety.",
      "D.24 reports consistency of the scheme over ACA₀, even without equal depths. The stated derivation depends on D.22.",
      "The lower pin is conditional. The separate star argument proposes a repair over ZFC. It does not certify the draft’s weaker base.",
      "treeUpper", "treeLower", "reviewRepair",
    ),
    conditional: true,
  },
  "FB", "Greedy insertion encodes decreasing assignments. This asks about parent choices inside a single tree, unlike finite Kruskal.",
  {
    status: "issue",
    title: "Why the lower pin is hollow",
    text: "A newly eligible type can come first and raise the chosen value from 1 to 2. Also, the last input of a comparison can miss the strict cutoff. The project version uses the least value and one spare coordinate. See DS for the argument.",
    refs: ["reviewRepair", "treeLower", "treeHeight"],
  },
);
entry(
  insertions, "TD", "Greedy trees · equal depth", "hex2", "claim",
  treeAuthor + " · A2.1′", "treeRule",
  "Keep the same insertion procedure and compare only the number of ancestors.",
  insert + "All the selected vertices must have the same depth.",
  band(
    "base", null, "", "Zermelo set theory suffices",
    "Theorem C.12 reports a proof already in Zermelo set theory. The displayed ZF / ZFC row is a coarser upper bound.",
    "", "No large-cardinal lower bound for the equal-depth condition. D.22 concerns a different target.", "treeUpper",
  ),
  "GT", "Ask only for equal depth. The stronger combined version also asks for agreement about the entirely lower ancestors.",
);
entry(
  insertions, "WS", "Williamson’s selection rule", "wave2", "claim",
  "Williamson · Friedman 1997, §4 · finite table form", "graphSel",
  "A table sees relative order and ties. It may only copy an earlier label or reject. Can the low labels be made constant by order type?",
  "Fix positive k,r,p. A table reads the joint order type of a k-tuple x, a list of r earlier k-tuples and their labels. It rejects or selects a label from the list. Find a finite A ⊆ ℕᵏ containing Eᵏ for |E| = p. Process by increasing maximum. Try all lists in A with each maximum below max x. Assign the least label selected, defaulting to min x. On each order type within Eᵏ, require either every label ≥ its input minimum or a single common label below min E.",
  band(
    "usub", "tsub", "Con", "Finite subtlety · manuscript reduction",
    "Theorem 4.4 covers arbitrary selectors. A comparison table is a special case.",
    "Theorem 4.15 claims a reduction from Proposition B to A, leading to Annals Lemma 5.3 and the consistency of the scheme.",
    "The comparison predicate in recursion II can be compiled into a finite table. The reversal has not been independently checked. It varies r and gives no automatic bound at r = 1 or 2.",
    "reviewSelection", "ffRec", "ffLo",
  ),
  "FB", "Replace arbitrary updates with a minimum over lists of earlier labels. The two papers both use the letter B for different statements.",
  {
    status: "published", title: "Williamson’s cap · 2019",
    text: "In this table version, prune above max E and delete all extraneous points at that height. Every surviving answer depends only on lower layers. The resulting top layer is precisely the grid’s. The published capped variant still refers to Friedman for independence. The subset-sum reversal is conjectural.",
    refs: ["capped", "reviewOther"],
  },
);

const shift = "Shifts and games";
const srp = (base, audit, ...refs) =>
  equivalence(
    "srp",
    "Con",
    "Con(SRP) · over " + base,
    "The source reports that consistency of the stationary Ramsey scheme suffices over " + base + ".",
    "The stated reversal recovers Con(SRP) over " + base + ". Each standard arity has its own axiom.",
    audit,
    ...refs,
  );
const lowerShift =
  "For every k,n,m ≥ 1 take a reflexive symmetric relation R on (ℚ ∩ [0,k])ⁿ determined by joint order type. Find f on Gⁿ with x R f(x) and no two distinct outputs R-related. On graph tuples with entries below 1 or in {1,…,k−1}, advancing those integers by one must preserve membership both ways. ";
entry(
  shift, "FR", "Free reductions · low coordinates", "pent", "announced",
  "Harvey Friedman · FOM 402 · 2.5 and 2.7", "valleys",
  "Each output alphabet becomes the next input alphabet. Earlier answers must survive every extension.",
  "For k,r,p ≥ 1 let t exceed a tower of twos of height 8krp. Give any relation R on {1,…,t}ᵏ. Choose board alphabets A,B with |A| = r and f ∶ Aᵏ → Bᵏ. Fix each input or follow an R-edge to a strictly smaller maximum. No two outputs admit such a step. Extend f p times under the same rules, each new domain equal to the old codomain. Initially at most kᵏ distinct integers may occur as coordinates of f(x) below min x.",
  srp("SEFA", "Announcement over arithmetic with superexponentiation. Count individual coordinates, even when the whole output tuple is not low. The two-extension claim in 2.3 prints a different bound."),
  "FB", "Count low coordinates and require repeated extension. A compatible chain is chosen in advance. There is no opponent choosing the next query.",
  {
    status: "announced", title: "Which answers have to survive?",
    text: "Our observation about this announcement is that the next alphabet can be reduced to the current one together with the coordinates of its outputs. Restrict the next map to that alphabet and continue. The old graph survives and the restrictions preserve freeness.",
    refs: ["valleys", "reviewSearch"],
  },
);
entry(
  shift, "K4", "Four nested independent sets", "square", "announced",
  "Harvey Friedman · FOM 409 · 6.1 and 6.5", "towers",
  "Four stages cover missing tuples. A single implication between the first two stages replaces the shift.",
  "For k ≥ 1 let t exceed a tower of twos of height 8k. In a digraph on {0,…,t}ᵏ every edge starts at an all-positive tuple and strictly decreases the maximum. Find independent S₁ ⊆ S₂ ⊆ S₃ ⊆ S₄. Exactly k distinct positive coordinates occur in S₁. Each tuple made from coordinates of Sᵢ but missing from it must point into Sᵢ₊₁ for i < 4. For x < y₁ < … < yₖ, if (y₁,…,yₖ) ∈ S₁ and (x,y₁,…,yₖ₋₁) ∈ S₂ then (x,y₂,…,yₖ) ∈ S₂.",
  srp("SEFA", "The increasing-property version of the kernel tower announcement. The relation is arbitrary subject to the two edge restrictions. The alternative upper-shift clause is separate."),
  "KG", "Compare the obligations of nested kernels on finite alphabets. The increasing-property version has no shift.",
);
entry(
  shift, "SR", "Stable richness · two samples", "wave", "announced",
  "Harvey Friedman · 20 April 2018 · Theorem 3.1", "richness",
  "Test coverage up to joint order type with two selected points. The solution must be nonempty.",
  "For large n relative to k on D = {0,…,kn}ᵏ mark n,2n,…,kn. Given an order-invariant relation let U(A) be targets hit from A with strictly larger maximum. Find nonempty A disjoint from U(A). For 0 ≤ q < n require (q,n,…,(k−1)n) ∈ A iff (q,2n,…,kn) ∈ A. Require A² × D and A² × (A ∪ U(A)) to realize the same order types over the marks. The samples may move.",
  srp("EFA", "Theorem 3.1 states the equivalence and §4 sketches the upper direction. The printed cutoff is n ≥ (8k)!!. Keep the nonempty condition. A version nine days later changes both the marks and the comparison.", "fuis"),
  "srp", "Weaken exact equality with the complement by testing the order types realized in the presence of two samples.",
);
entry(
  shift,
  "IC",
  "Invariant free choice",
  "petal",
  "claim",
  "Harvey Friedman · August 2024 · chapter draft",
  "fic24",
  "A finite choice function has to work on the very numbers generated by using it.",
  lowerShift +
    "G consists of values of terms from 0,…,k using at most m occurrences of the coordinate functions of f. The outputs are in the original rational cube.",
  srp(
    "PRA",
    "Theorem 3.5. Theorem 3.1 depends on separate derivation and reversal chapters. The author lists this chapter as being superseded. Its bounded-field companion has the same claimed strength.",
    "fIndex",
    "fic26",
    "fic25",
  ),
  "IM",
  "Omit midpoint and count function occurrences. The 2024 proof routes the converse through a restricted choice principle.",
);
entry(
  shift,
  "IM",
  "Choice with midpoint",
  "wave2",
  "claim",
  "Harvey Friedman · December 2023 · manuscript",
  "fic23",
  "Adding midpoint to the finite term language helps recover a dense order in the reversal.",
  lowerShift +
    "G uses terms of depth at most m formed with 0,…,k, midpoint and the coordinate functions of f. Outputs belong to the original rational cube.",
  srp(
    "PRA",
    "Use §3 and Theorem 4.5. The abstract suppresses midpoint. The body of the paper explains why its reversal uses it. The later chapter changes the term bound.",
    "fic24",
  ),
  "srp",
  "Finite restrictions approximate a maximal independent set by choosing a related representative for each input.",
);
const ush = "Upper shift adds 1 to each nonnegative coordinate and fixes negative ones. ";
const down =
  "Edges depend only on the order type of the concatenated endpoints and strictly decrease the maximum coordinate. ";
entry(
  shift,
  "KG",
  "Kernels in finite games",
  "pent",
  "announced",
  "Harvey Friedman · 2010 · FOM 433",
  "fGames",
  "Extend a finite game board while preserving winning moves and their shifts.",
  down + ush +
    "For each such graph on ℚᵏ and length r find finite boards A₁,…,Aᵣ. Aᵢ₊₁ must include every k-tuple from 0 and the coordinates on Aᵢ. Let Wᵢ be the kernel on Aᵢ, the moves leaving the opponent no winning reply. Both Wᵢ and its shift must lie in Wᵢ₊₁.",
  srp(
    "EFA",
    "Proposition 5.1 and Theorem 5.3. Proposition 5.2 bounds rational heights. Finite induced games terminate by strict descent. Descent in all of ℚ alone would not guarantee termination.",
  ),
  "srp",
  "A kernel gives an independent set that every outside vertex can enter. The game formulation tests compatibility as the boards grow.",
);
entry(
  shift,
  "UK",
  "Upper shift kernels",
  "hex",
  "announced",
  "Harvey Friedman · 2010 · draft §2",
  "fKernel",
  "Choose one finite alphabet that works for every permitted digraph at the given arity.",
  down + ush +
    "For n > k > 1 choose finite rational A containing 0. Each such graph on Aᵏ needs an independent S containing shifts of its members of height ≤ n. Each outside x of height ≤ n must point into S at height ≤ h(x)ᵏ + k. Height h is the largest absolute numerator or denominator in reduced coordinates.",
  srp(
    "ACA₀",
    "The draft sketches approximation and compactness. It also states a height bound on A. The converse for the infinite theorem relies on further work.",
  ),
  "KG",
  "One bounded kernel meets all obligations up to a height cutoff.",
  {
    status: "conjecture",
    title: "Weaker base proposed",
    text:
      "The end of §2 anticipates EFA as a sufficient base for this equivalence. The displayed report uses ACA₀.",
    refs: ["fKernel"],
  },
);
entry(
  shift,
  "US",
  "Shifted free sequences",
  "wave",
  "issue",
  "Harvey Friedman · 2014 · extended abstract",
  "fReduce",
  "The chosen vertices and their shifts must stay independent, while initial segments cover newly generated vertices.",
  ush +
    "Use the order-invariant graphs of Definition 1.4 on rational sets of size ≤ k. For all k,n,r ≥ 1 choose vertices x₁,…,xᵣ jointly free with their shifts. Whenever s = (8kni)! ≤ r, every size-≤k subset y of {0,…,n} ∪ x₁ ∪ … ∪ xᵢ occurs by s or has a neighbor by s of maximum ≤ max y. Set max ∅ = 0.",
  null,
  "srp",
  "Add shift compatibility to the finite free-set reduction problem. The factorial deadline makes the obligations finite.",
  {
    status: "issue",
    title: "As printed, it has an elementary proof",
    text:
      "The printed definition of order equivalence compares two sets only through xᵢ < yⱼ. Then adjacency depends only on the sizes of the two sets, and the statement has an elementary proof. The abstract announces an equivalence over EFA with the consistency of SRP (Theorem 3.5), without a full proof. That does not fit the printed statement if SRP is consistent. Found by an AI reader.",
    refs: ["fReduce"],
  },
);

entry(
  shift,
  "TC",
  "Touching independent vertices",
  "wave",
  "announced",
  "Harvey Friedman · Finite Invariant Constructions · chapter outline",
  "fic25",
  "Can every list be matched to independent neighbors while respecting the last shift? The height bound is still a placeholder.",
  ush +
    "In an order-invariant graph on rational k-tuples in [−n,n], take v₁,…,vᵣ and the shift of vᵣ, all vertices. Match each to an equal or adjacent vertex w₁,…,wᵣ and the shift of wᵣ. These matches must be jointly independent. Each wᵢ has a proposed double-exponential height bound in k and the height of vᵢ.",
  null,
  "IC",
  "A finite list of neighbors replaces a generated choice function.",
  {
    status: "announced",
    title: "Bound still to be specified",
    text:
      "The abstract announces an upper argument in EFA + Con(SRP) and a reversal over PRA. It prints ? for the bounding function. No specific numerical bound is inferred here.",
    refs: ["fic25", "fIndex"],
  },
);
const caution = "Textual checks";
// These are records of printed formulations. Even the versions with announced
// equivalences have no plotted range or implication rule.
function checkText(id, name, by, source, from, summary, statement, title, text, ...refs) {
  entry(
    caution, id, name, "square", "issue", "Harvey Friedman · " + by, source,
    summary, statement, null, from, "From Harvey Friedman, " + by + ".",
    { status: "issue", title, text, refs: [source, ...refs, "reviewChecks"] },
  );
}
checkText(
  "WA", "Wild anticipation", "FOM 364 · §3", "wild", "I3",
  "The proposed I3–I2 comparison fails in a one-move game with the empty relation.",
  "Alice may play a factorial. Bob extends a partial function by at most one input. Acceptance requires a value above the minimum. Rejection needs a related witness at smaller maximum. The final cross sections must map the indicated pieces of the domain into themselves.",
  "One move forces incompatible answers",
  "Take k = n = 1 and s = 9!. Alice plays 8!. The empty relation forces acceptance, so g(8!) > 8!. At r = 9 the cross section fixes zero coordinates. Its domain inside [8!,9!) is {8!}, forcing g(8!) = 8!. This reads the stray f as the map being defined.",
);
checkText(
  "IS", "Internal upper shift", "FOM 367 and correction 368", "sections", "hn",
  "Even after the correction, the claimed HUGE comparison fails on the empty relation.",
  "Seek nested finite A₁,…,Aₖ of rational k-tuples. Through stage k−2, Aᵢ must agree on nondecreasing tuples with the cube of its coordinates and zero minus R[Aᵢ₊₁]. The shift of Aᵢ lies in Aᵢ₊₁. Each lower section of shifted Aᵢ₊₂ at a coordinate of Aᵢ must equal a lower section of Aᵢ₊₂ at a coordinate of Aᵢ₊₁.",
  "The section at zero cannot be matched",
  "Take k = 5 and R empty. Testing nondecreasing tuples forces the zero tuple and all constant tuples over each of the first three fields. The shift fixes negatives and increases nonnegatives by one. At 0 the shifted third set has empty section, but every candidate y from the second field has its constant tail in the unshifted third section.",
  "sectionsFix",
);
checkText(
  "LC", "Lower chains on distinct tuples", "FOM 372 · §6", "chains", "IS",
  "The distinct-coordinate versions accept empty sets at every stage.",
  "In Propositions 6.6, 6.7 and 6.10, test maximality on tuples with distinct entries drawn from the current coordinates together with zero. Require nested stages with shift closure and matching lower sections.",
  "Empty stages pass",
  "For k ≥ 3 there is no tuple of distinct entries from zero alone. Empty stages have no coordinates requiring sections, and their shifts stay empty. In 6.2, which uses all tuples, the full relation instead makes the demanded nonedge at zero impossible for two stages.",
);
checkText(
  "EG", "Extreme greedy towers", "FOM 379 · §3", "greedy", "LC",
  "Requiring the first coordinate to be strictly largest leaves no initial test. FOM 382 supersedes this version.",
  "In a nested tower, test greedy membership at the next stage only for tuples from the current coordinates and zero whose first coordinate exceeds the rest. Also keep upper shifts and the specified section of the shifted field.",
  "Empty stages pass",
  "With empty stages the only generated tuple is constant zero. It fails the strict comparison, both sides of the section condition are empty, and all inclusions hold. This check concerns the earlier text alone.",
  "superseded",
);
checkText(
  "DC", "Extreme greedy down cliques", "FOM 385 · Theorems 1, 3–4", "downClique", "EG",
  "A complete loopless digraph contradicts the first forced shift in the proposed HUGE test.",
  "Start a sequence with two zero tuples. At the first reply take the extracted tuple or a strictly smaller nonneighbor. A reply in the designated box forces its successor shifted by one. The tail from position two must have no edge from a higher maximum to a lower one.",
  "Five positions suffice",
  "Take k = n = 5. The first extracted tuple is zero. Every strictly smaller vertex is a neighbor, so position three is zero and position four is all ones. The edge from position four to position two violates the down-clique condition.",
);
checkText(
  "U3", "Upper image stability · FUIS/3", "29 April 2018 · §4", "fuis", "SR",
  "The later formulation loses nonemptiness. Its proposed consistency equivalence collapses.",
  "On D = {0,…,n}ᵏ use marks bᵢ = floor(n/i). Membership of (b₁,…,bₖ₋₁,q) and (b₂,…,bₖ,q) in S must agree for q < bₖ. Let U(S) be the targets reached from S with strictly increased maximum. Compare order types over the marks in U(S) × S² and (D ∖ S) × S².",
  "The empty set works for every relation",
  "For S empty, stability holds and both products are empty. The April 20 formulation SR explicitly requires nonemptiness. It also changes the marks and the comparison. The two claims must be kept separate.",
  "richness",
);
checkText(
  "PQ", "Pointed continuations · Q", "June 2023 · §3.3", "pointed", "hn",
  "A finite HUGE claim is still missing a precise section condition and a public proof in the sources checked.",
  "Proposition Q asks whether every negative initial sequence admits arbitrarily long finite series of ultra* full pointed continuations. In Definition 3.3.5 the required shifted set is expressed using a relation S whose connection to the sequence is unspecified.",
  "Incomplete definition · no counterexample claimed",
  "The author’s index, item 121, removes L and P but leaves Q. The text claims equivalence over EFA to consistency of the finite huge scheme. Cheng’s 2025c reference is listed as a manuscript in preparation.",
  "fIndex", "cheng",
);
entry(
  caution,
  "HB",
  "Shift-closed finite bases",
  "square",
  "issue",
  "Harvey Friedman · 2016 · FOM 653, Proposition 4.2",
  "fBasis",
  "The claimed Con(HUGE) comparison fails a direct check of the displayed closure condition.",
  ush +
    "For each order-invariant R on rational k-tuples, seek a basis B for {0,…,2k}ᵏ and a basis C for B, both finite. A basis must cover each nondecreasing tuple over the input coordinates by membership or an R-edge to a smaller maximum. The printed requirement C ⊇ B ∪ ush(C) is already enough to test the claim.",
  null,
  "US",
  "A finite basis is asked to contain shifted tuples. Which set is shifted matters.",
  {
    status: "issue",
    title: "Counterexample to the printed requirement",
    text:
      "Take R empty. The zero tuple must lie in B and hence C. Closure under upper shift puts every constant positive integer tuple in C. This contradicts finiteness before applying the section or height conditions. The same text recurs in FOM 656. No emendation is presumed.",
    refs: ["fBasis", "fBasisAgain"],
  },
);
entry(
  caution,
  "OT",
  "Greedy cliques with an open thread",
  "pent",
  "issue",
  "Harvey Friedman · 2010 · FOM 386",
  "fThread",
  "A length-two witness bypasses the proposed finite test, including the version aimed at the huge hierarchy.",
  "Seek a finite greedy clique sequence starting with the zero tuple. The reply and shift conditions run over 2 ≤ 2m ≤ n−1. Entries from position 2 form a clique. A thread starts at index 1 and looks for a smaller entry through index 2 raised to the current index. Its last search window must fit in the sequence.",
  null,
  "KG",
  "Greedy replies and an open thread were proposed as a way to force long finite play.",
  {
    status: "issue",
    title: "Endpoint check on the posted version",
    text:
      "Take n = 2, a zero tuple and a positive constant tuple. There is no required reply, the tail is a singleton and the first search window ends at 2 with no smaller tuple. This concerns the literal index range. The author flags the need for checks. No bound is imported.",
    refs: ["fThread"],
  },
);
const mahlo = "Finite set equations";
const mah = (audit, ...refs) =>
  equivalence(
    "mahScheme",
    "Con",
    "Con(MAH) · over ACA",
    "The source reports sufficiency of Con(MAH), with MAH adding a strongly n-Mahlo cardinal at each standard degree.",
    "The proposed reversal recovers consistency of that scheme over ACA.",
    audit,
    ...refs,
  );
entry(
  mahlo,
  "FE",
  "Logarithmic set equation",
  "diamond",
  "announced",
  "Harvey Friedman · December 2005 · abstract",
  "fEq",
  "Compare two iterated images after rounding every coordinate down to a logarithmic bin.",
  "Take k,n ≥ 1, t ≥ (8k)! and X = {1,…,n}ᵏ. Let R ⊆ X³ × X depend only on joint order type and have output maximum strictly above all input coordinates. Write D(B) = R[B³]. Find A ⊆ X disjoint from D(A) such that D(D(A ∖ {(t,…,t)})) and D(X ∖ A) have equal images under coordinatewise floor log base t+1.",
  mah(
    "Proposition A and Theorems 1.12–14. The forward direction is stated already over EFA. Removing every tuple containing t is a separate strengthening. The abstract also compares smaller domain cutoffs.",
    "fIndex",
  ),
  "mahScheme",
  "One image is the elementary comparison in Theorem 1.11. Applying the image operator once more leads to the announced reversal.",
);
const paths =
  "Let k,n ≥ 1, X = {1,…,n}ᵏ and t = (8k)!. In any directed graph on X depending only on joint order type with max x < max y on edges x → y, find an independent A. ";
const pathEnd =
  " reachable in three steps from X ∖ A must be reachable in four steps from A with all starts containing t omitted.";
const correction =
  "Historical FOM version. Posting 259 reports corrections. The December set-equation abstract uses a different test. Treat the calibration as provisional.";
entry(
  mahlo,
  "AP",
  "Four-step antichains",
  "oct",
  "announced",
  "Harvey Friedman · November 2005 · FOM 258",
  "fPaths",
  "A path of length three from the complement has to be matched by a path of length four from the antichain.",
  paths + "Every tuple of powers of t+1, including the zeroth power," + pathEnd,
  mah("Proposition A and Theorems 1.8–9. " + correction, "fFix", "fEq"),
  "mahScheme",
  "A binary graph encodes repeated forward images. Only tuples on a sparse power grid need to match.",
);
entry(
  mahlo,
  "A1",
  "Three powers only",
  "tri",
  "announced",
  "Harvey Friedman · November 2005 · FOM 258",
  "fPaths",
  "Restrict the same comparison to the first three powers. The announcement places it much lower.",
  paths + "Every tuple from {1,t+1,(t+1)²}" + pathEnd,
  equivalence(
    "pa",
    "Con",
    "Con(PA) · over PRA",
    "Theorem 3.1 claims that Con(PA) suffices for A1.",
    "The reverse implication is also stated over PRA. The comparison here is ordinary consistency.",
    correction,
    "fFix",
  ),
  "AP",
  "Hold the path lengths fixed and shrink the set of tested endpoints.",
);
entry(
  mahlo,
  "BR",
  "Boolean relations · sections",
  "hex2",
  "announced",
  "Harvey Friedman · 2002 · FOM 145",
  "fBrt",
  "A finite set must account for the minima of many sections while avoiding two other sets.",
  "Let T ∶ ℕᵏ → ℕ be piecewise affine with natural coefficients on finitely many regions given by linear inequalities. For any finite A of sufficiently large double factorials, find finite B with A, B and C = {T(y) ∣ y ∈ Bᵏ, T(y) > max y} pairwise disjoint. For each prefix x from A, the minimum of T(x,y) over completions y from B belongs to their union. Use the first k entries if x is longer.",
  mah(
    "Finitary Proposition 1. This is the formulation in that post. The threshold is left qualitative. The status does not transfer to all Boolean relation theory.",
  ),
  "mahScheme",
  "Upper restriction keeps just the outputs above all arguments. Disjointness couples this condition to the section minima.",
);

entry(
  mahlo, "IX", "Induced copies avoiding one integer", "diamond", "announced",
  "Harvey Friedman · January 2006 · Proposition C", "copies",
  "Forbid a single coordinate in a copy while keeping exactly the same power vectors.",
  "For k,n,r ≥ 1 put b = (8kr)!. On {1,…,n}ᵏ take a digraph determined by the joint order type of the endpoints, with strictly increasing maximum along edges. Find independent A such that every set of at most r vertices outside A has an isomorphic induced copy among the outgoing neighbors of A. The copy and the original must contain exactly the same vectors made wholly of powers of b, including b⁰. No coordinate of the copy may be b−1.",
  mah("Theorem 3 is announced in a four-page abstract. Without the exclusion, take every vertex not reached from earlier chosen vertices in order of increasing maximum. Its complement is the outgoing neighborhood and every set copies itself."),
  "mahScheme", "The sparse power grid must survive a change of copy. The test is induced isomorphism, distinct from the path conditions in AP.",
);

entry(
  "Consistency encodings", "ZM", "Zero matrix products", "square", "published",
  "Olivier Finkel · 2019 · integer matrices", "mortality",
  "For one specially constructed list, excluding a zero product expresses consistency of ZFC with one inaccessible. This example encodes proof search.",
  "Fix Finkel’s finite list of 3 × 3 integer matrices for p = 1. For every nonempty finite word on this list, is its product nonzero? Repetitions are allowed. Changing p changes the constructed list.",
  band(
    "ni", "i", "Con", "Two inaccessibles suffice · one in the encoded theory",
    "Use n = 2 on the upper row. The higher inaccessible gives a rank model of ZFC containing one inaccessible.",
    "Absence of a zero product for this list is equivalent to consistency of ZFC with at least one inaccessible. Under consistency the one-inaccessible theory cannot prove it.",
    "The general construction codes a contradiction search for each fixed p. The precise calibration was checked in the author’s slides. The journal full text was unavailable.",
    "finkel", "reviewOther",
  ),
  "i", "Encode the search for a contradiction by a finite correspondence problem and matrix multiplication. This is a family of constructed instances.",
);

const trees = "Trees and words";
entry(
  trees,
  "KT",
  "Finite Kruskal",
  "wave",
  "published",
  "Harvey Friedman · finite tree theorem",
  "fTrees",
  "The trees may grow by one vertex per step. Can a sequence avoid all earlier embeddings?",
  "For each m find N such that in any sequence T₀,…,Tₙ with n = N and |Tᵢ| ≤ m+i, some i < j admit an injection Tᵢ → Tⱼ preserving binary meets. Trees are finite rooted partial orders.",
  band(
    "base",
    "atr",
    "R₁",
    "Beyond predicative analysis",
    "ZFC suffices by Kruskal and finite branching. Friedman gives the sharper upper system Π¹₂-TI with full induction.",
    "The finite statement implies 1-consistency of ATR₀. The survey places the growth threshold at the small Veblen ordinal.",
    "The lower pin is deliberately coarse. It does not claim an equivalence at ATR₀. The colored TREE function uses a different size parameter.",
    "bekl",
  ),
  "atr",
  "Control the size at index i to make the tree of possible counterexamples finitely branching.",
);
entry(
  trees,
  "LS",
  "Long finite sequences",
  "square",
  "published",
  "Harvey Friedman · JCTA · Long Finite Sequences",
  "fSeq",
  "The same word supplies both blocks. The starting position sets the length of each block.",
  "For each alphabet size k ≥ 1 there is N such that every length-N word has i < j with 2j ≤ N and block i,…,2i a subsequence of block j,…,2j. The positions retained inside the later block need not be consecutive.",
  band(
    "base",
    null,
    "",
    "Finite existence and growth",
    "Higman’s lemma and finite branching give existence in ZFC. This is a coarse sufficient point.",
    "",
    "Sections 5–6 study the maximum bad length n(k), including n(1) = 3 and n(2) = 11. Theorem 5.16 gives domination beyond primitive recursive functions. A huge value for n(3) would not by itself show independence.",
    "fWords",
  ),
  "KT",
  "Replace tree embedding with subsequence embedding, and require the compared words to be overlapping windows of a single word.",
);

const ramsey = "Ramsey principles";
const paR = (audit, ...refs) =>
  equivalence(
    "pa",
    "R₁",
    "1-consistency of PA",
    "Uniform arithmetic Σ₁ reflection for PA suffices in the standard calibration.",
    "The uniform finite assertion gives 1-consistency of PA. A single numerical instance has no such implication.",
    audit,
    "bekl",
    ...refs,
  );
entry(
  ramsey,
  "PH",
  "Paris–Harrington",
  "tri",
  "published",
  "Paris & Harrington · 1977",
  "phPaper",
  "A homogeneous set must also be large relative to its own first member.",
  "For each dimension d, number of colors r and minimum size m, all positive, find N so every r-coloring of d-element subsets of {0,…,N−1} admits a homogeneous H with |H| ≥ m and |H| ≥ min H.",
  paR(
    "The largeness condition is essential. The survey uses a strict-inequality convention. Pelupessy studies how weakening the size condition changes provability.",
    "ram3",
  ),
  "pa",
  "Add a self-referential size requirement to ordinary finite Ramsey.",
);
entry(
  ramsey,
  "KM",
  "Regressive Ramsey",
  "pent",
  "published",
  "Kanamori & McAloon · Pelupessy §§1.3–4",
  "ram3",
  "The minimum of a tuple controls both the allowed color and what the color may depend on.",
  "For d,m,a ≥ 1 there is R ≥ a such that every coloring of d-element subsets x of {a,…,R} by naturals ≤ min x has an m-element H on which any two d-subsets with the same minimum receive the same color.",
  paR(
    "Pelupessy’s identity-function version, Theorems 5–6. The usual strict regressive version changes the endpoint convention. The arity varies.",
  ),
  "PH",
  "Replace the single homogeneous color by one color per minimum.",
);
entry(
  ramsey, "KS", "Regressive pairs", "tri", "published",
  "Kojman & Shelah · Theorem 2(3)", "kojman",
  "The least sufficient size eventually exceeds every primitive recursive function. The arity here is fixed at two.",
  "For each k find N. Color every pair 1 ≤ i < j ≤ N with a natural number less than i. Seek k points on which all pairs with the same smaller endpoint have the same color.",
  band(
    "base", null, "", "Ackermannian growth · coarse upper only",
    "ZFC suffices by successive thinning at each smaller endpoint and a finitely branching tree of bad colorings.",
    "", "The growth theorem concerns pairs. The PA independence comparison on the KM card varies arity. No large-cardinal lower bound for pairs was found.",
    "palette", "dreams", "reviewShelah",
  ),
  "KM", "Fix the arity at two and use the strict color bound. Shelah’s Logical Dreams discusses the distinct problem of large-cardinal strength.",
);
entry(
  ramsey,
  "AR",
  "Adjacent Ramsey",
  "diamond",
  "published",
  "Friedman · Pelupessy, Theorems 1–2",
  "ram3",
  "Two overlapping tuples only have to compare coordinate by coordinate.",
  "For positive d,r find R. Every C ∶ {0,…,R}ᵈ → ℕʳ with max C(x) ≤ max x + 1 admits a strictly increasing (d+1)-tuple on which the value on the first d entries is ≤ the value on the last d entries coordinatewise.",
  band(
    "base",
    "pa",
    "⊬",
    "Finite adjacent Ramsey · identity bound",
    "ZFC proves the finite theorem. A bad sequence of arbitrarily large finite colorings would yield an infinite one by finite branching.",
    "PA does not prove the uniform principle. Theorem 2 also separates fixed dimensions from corresponding induction fragments.",
    "⊬ records nonprovability in the lower theory. No reflection equivalence is inferred from that separation.",
  ),
  "KM",
  "Move the bound from the minimum to the maximum and compare consecutive windows instead of all subsets.",
);

const descent = "Termination";
entry(
  descent,
  "GS",
  "Goodstein termination",
  "oct",
  "published",
  "Goodstein · Kirby & Paris · Rathjen §2",
  "good",
  "Every move can make the number much larger, yet a hereditary base-change sequence reaches zero.",
  "Start with any natural number at base 2. While positive, write it in hereditary base b, recursively expanding exponents, replace every base b by b+1 and subtract one. Increase b by one and repeat. Some finite step reaches zero.",
  paR(
    "This is the special successor-base process. Allowing an arbitrary infinite sequence of bases changes the logical form. The survey gives the standard reflection calibration.",
  ),
  "pa",
  "Replacing the base by ω yields a decreasing ordinal below ε₀.",
);
entry(
  descent,
  "HY",
  "Kirby–Paris hydra",
  "wave2",
  "published",
  "Kirby & Paris · 1982",
  "hydra",
  "A tree grows in response to cuts. Bound all battles from a given finite start.",
  "For every finite rooted tree there is a bound on play length. On turn n starting at 1 remove a nonroot leaf. If its parent is not the root, attach n additional copies of the now-pruned parent subtree at the grandparent. Stop at the root alone.",
  paR(
    "Use the move number for the regrowth count. Finite branching makes the bound equivalent, in ordinary mathematics, to termination for every play. The survey gives the standard hydra calibration.",
  ),
  "GS",
  "Branch replication plays a role similar to increasing the numeral base.",
);
const wormRule =
  "At step t starting at 1 erase a leading 0. For a positive successor a, take the longest initial block with entries ≥ a, decrease only its first entry by one and replace that block by t+1 copies of the modified block, keeping the suffix once. ";
const wormAuthors = "Fernández-Duque, Joosten, Pakhomov, Papafilippou & Weiermann · 2022";
entry(
  descent,
  "EW",
  "Every worm dies",
  "wave",
  "published",
  "Beklemishev · arithmetic worms",
  "worms",
  "A prefix of a finite word replicates at each successor step.",
  "Every finite word of natural numbers eventually becomes empty under this rule. " + wormRule,
  paR(
    "EWD at alphabet ω. The ordinary natural-number alphabet allows arbitrarily high finite entries. See the fixed-alphabet and transfinite variants for distinct reversals.",
    "wormsRev",
  ),
  "HY",
  "Encode a regrowth operation in a word of modal indices.",
);
entry(
  descent,
  "E2",
  "Binary worms",
  "hex",
  "published",
  wormAuthors,
  "wormsRev",
  "Restrict the worm to the alphabet {0,1}. This separates a fragment of arithmetic.",
  "Every finite binary word eventually becomes empty. " + wormRule,
  equivalence(
    "is1",
    "R₁",
    "1-consistency of IΣ₁ · over EA",
    "Theorem 9 with n = 1 gives EWD₂ from 1-consistency of IΣ₁.",
    "Conversely EWD₂ implies 1-consistency of IΣ₁.",
    "Theorem 9 has a separate comparison for each fixed positive n, with alphabet size n+1 and fragment IΣₙ.",
    "worms",
  ),
  "EW",
  "Fix the largest allowed symbol before quantifying over words.",
);
entry(
  descent,
  "ETW",
  "Worms beyond ω",
  "petal",
  "published",
  wormAuthors,
  "wormsRev",
  "Allow a second copy of the naturals as symbols. A finite word still has a finite code.",
  "Use letters below ω·2, coded by pairs (0,i) and (1,i) for i in ℕ. " + wormRule +
    "For a leading limit ω, replace it by its t-th fundamental-sequence entry as in Definition 4. Every word eventually empties.",
  equivalence(
    "aca",
    "R₁",
    "Full induction · 1-consistency",
    "Over EA the paper derives termination from 1-consistency of its truth theory PA(T).",
    "Theorem 8 gives the converse. Theorem 7 supplies the comparison with ACA.",
    "The alphabet bound is ω+ω. The theory uses arithmetical comprehension with full induction, distinct from ACA₀.",
    "worms",
  ),
  "EW",
  "Adding the limit letter changes the descent rule and moves the reversal to a second-order theory.",
);
entry(
  descent,
  "BD",
  "Descending positive braids",
  "hex2",
  "published",
  "Carlucci, Dehornoy & Weiermann · 2011",
  "braids",
  "How long can three-strand braids decrease if their complexity budget grows quadratically?",
  "For each k there is m excluding a strictly descending sequence b₀,…,bₘ of positive 3-braids in Dehornoy order with ‖bₜ‖ ≤ k+t². The norm is the least ℓ for which b left-divides Δᶩ in the positive monoid, Δ = σ₁σ₂σ₁. In the authors’ order b < c when b⁻¹c admits a word whose highest-index generator occurs only positively.",
  band(
    "base",
    "is1",
    "⊬",
    "Quadratic growth · Theorem 3.7",
    "Proposition 3.5 gives the finite bound by well-ordering and finite branching. ZFC is a coarse sufficient theory.",
    "IΣ₁ does not prove the quadratic version. Each fixed constant allowance in place of t² is provable there.",
    "The result separates two complexity budgets for the same order. It gives no large-cardinal lower bound.",
    "braidPub",
  ),
  "HY",
  "Braid descent gives a different termination test. The paper uses its G₃ sequences to rule out a proof in IΣ₁.",
);
