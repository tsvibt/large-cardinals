# The atlas as a static site

The atlas was built by OpenAI Codex (GPT models) with a small local server. Claude (claude-opus-5-6) turned it into static files on 31 December 2026 and wrote this page. Nothing here is peer reviewed.

## Build and preview

    python3 site/build.py --stamp 2026-12-31b
    python3 tools/preview.py ../deploy/builds/2026-12-31b
    python3 site/checks/run.py ../deploy/builds/2026-12-31b

Run these from the root of the repository. The build writes `site/` (the files to upload), `MANIFEST.sha256` and `SECURITY.md` into `deploy/builds/<stamp>/` beside the repository. Use `--out` for another folder. The same inputs and stamp give the same bytes.

The preview listens on this computer only and prints its address. It refuses what the web server refuses and sends the same file types and headers. It is not required: a build is plain static files, so any static file server on your own computer shows it too. `tools/preview.py` only adds the production headers.

The build uses the Python standard library, the `markdown` module, and KaTeX for the formulas (see "Formulas"). KaTeX needs `deno`, or `node` where there is no `deno`. The checks need `deno` and Google Chrome.

## Where things go

| place | content |
|---|---|
| `app/` | interface code and style sheets, no content |
| `app/core.js`, `base.css` | shared pieces: building elements, the address, saved settings, what Escape closes; colours, header, buttons, dialogs |
| `app/bar.js`, `bar.css` | tabs, the row of controls above the chart, and the key, which explains every mark of the map once and is closed at first |
| `app/map.js`, `map.css` | the strength map, with its row and column sizes |
| `app/principle.js`, `principle.css` | the panel of a principle: one column with the header, the definition, the strength bounds, the work in Lean, the related principles, and folds for the rest |
| `app/record.js` | loads the record of a principle, builds its text from a fixed list of elements, and makes the small frame with the class of a statement, such as Π⁰₂ |
| `app/selection.js`, `selection.css` | the panel of a landmark. It hands a principle to `principle.js` |
| `app/math.css` | formulas, in the atlas and in the reading pages |
| `app/strip.js`, `strip.css` | the selected entry in short, over the chart on screens up to 1030 px wide. A press anywhere on it leads to the panel with the definition |
| `app/list.js`, `list.css` | the list of the project's principles: a table, or cards where the list is narrow |
| `app/implications.js`, `origins.js`, `library.js`, `news.js`, `lists.css` | the other views, and the news: closed at first at every width, a column behind a tab at the right edge, and a page of its own up to 1030 pixels |
| `app/dialogs.js` | reading guide, search, lists of sources, and the hover text |
| `app/app.js` | starts the atlas and draws it again when the address changes |
| `data/catalog.js` | landmarks (`rows`), principles, origins, and the table of references |
| `data/hierarchy.js`, `data/implications.js`, `data/archive.js`, `data/local.js` | more landmarks, the proved comparisons between them, older comparisons |
| `data/principles/<code>.json` | the record of one principle: statement, bounds, relatives, history, sources and reviews. `data/principles/README.md` explains the fields |
| `data/lean.json` | what the site says about the Lean builds: the lines `CI:` of `lean/README.md`, one for each package, and its sentence about readings by humans. Both have to agree with that page |
| `data/literature.js` | entries from the literature, with their status |
| `data/details.js` | the tags at the lower ends of bars, and the landmarks that stay when their family is folded |
| `data/news.js`, `data/guide.js` | the news column and the reading guide |
| `data/sources.json` | one record for each source note: label, title, branch, commit, path |
| `config.json` | the one switch for links to the repository on GitHub: `"repo_public"` is `true` or `false` |
| `app/mark.svg`, `app/github.svg` | the sign of the atlas, and GitHub's own mark (its origin is given below) |
| `data/source-map.json` | where the public copy of each source is, and its status |
| `data/pages.json` | the reading pages and their Markdown files under `literature/` |
| `records.py` | checks the records and typesets them. `build.py` calls it |
| `latex.py`, `latex.mjs` | typeset the formulas with KaTeX during the build |
| `vendor/katex/` | KaTeX 0.19.1, with its license, its origin and its checksums |
| `texmath.py` | the older converter, for a formula that KaTeX refuses |

The style sheets load in the order base, bar, map, math, selection, principle, strip, lists, list, and a later one wins over an earlier one of equal weight. In `app/`, `core.js` imports none of the view files. `layout.js`, `relations.js`, `inference.js`, `art.js`, `panels.js` and `zoom.js` hold the arrangement of the map, the arrows, the computed implications, the drawings, the dividers and the page zoom.

## Addresses

An address such as `#map/FC` names a view and an entry. Small letters do as well: `#map/fc` is the same entry. Three landmarks have the code of a principle as their id, in small letters: `#map/s`, `#map/ds` and `#map/sh` are the landmarks, and `#map/S`, `#map/DS` and `#map/SH` the principles. An address that names nothing known opens F.

## What is published by itself

A program builds the site from `main`, checks it and uploads it. It takes the content from the newest commit and the site code from the last commit that was read by the publishing side. Site code is everything under `site/` except this file and the `.js`, `.json` and `.md` files of `data/`, and everything under `tools/`.

The scripts in `data/` are content as long as a change adds only data: texts, numbers, lists, objects, and calls of helper functions that the file already has. A new function, condition, loop, import or template text is code. Then nothing of that commit is published until it has been read.

A change of `checks/` that the content needs, such as a new count, is code too. Put it in the same push and say so in a ledger entry.

## Add a principle

1. Add an object to `principles` in `data/catalog.js`. Copy the shape of a neighbour. `top` and `bottom` in a range are ids of landmarks.
2. Add at least one line to `origins` in the same file. The checks ask for it.
3. Add the source to `data/sources.json`, and a row to `data/source-map.json`. Ids use letters and digits only.
4. Write its record (next section). The build stops if a principle has none. Where the sources do not fix a statement, the record says what is missing, and the panel shows "Statement not yet written up here."
5. Add a news item to `data/news.js` if it is news.

The field `summary` of an entry is one sentence about it. No page shows it, and the checks look for it in every view.

Each item of the news has an address, `#news/<day>-<first six words of its title>`. The build makes it from the title, so a new title gives a new address and old links open the news at the top. The build stops if two items get the same one.

Some checks state exact counts, for example the number of groups on the default map. Change those numbers in `checks/atlas.mjs` when the content changes, after looking at the map.

## The record of a principle

The panel shows what stands in `data/principles/<code>.json`. The name of the file is the code in small letters, with `-plus` for a plus sign. Copy a neighbour and read `data/principles/README.md`.

- The texts are Markdown with TeX between dollar signs. No HTML, no headings, no web addresses: a link to the literature is a key of `references` in `data/catalog.js`, and a link to a file is its path in this repository.
- A bound names its landmark by the id of a row on the map. Its status words are checked: only a bound with a Lean theorem can say "Lean-checked", and the build looks for that theorem at the named line.
- The bars on the map still come from `data/catalog.js` and `data/literature.js`. Change both in the same commit. The checks fail when an end of a bar is not a main bound of the record, and when a main bound or a Lean bound of the record is at another landmark than the bar. The table `beside` in `checks/atlas.mjs` names the few bounds that may be, each with its reason.
- `lean` says what Lean checks besides the bounds, and what is open there. Whoever adds work in Lean for a principle fills it in the same commit. `data/principles/README.md` says what to write. The panel shows it in the part "Lean", together with the Lean-checked bounds, and says how far the work goes in a line under the name. The words for this are `leanWords` in `app/record.js`, and the key explains them. The list and the search mark only the principles that are partly formalized, because the tick of the glyph already stands for a Lean-checked bound.
- `complexity` gives the class of the statement as it is written. It stands beside the name in the panel, in every list of names, in the search, and on the map where the columns are wide enough. The record has to name a source for it, or say in one sentence how it was counted. A record without a class says why.
- In a variant, `[[differs]]` at the start of a paragraph or list item marks what differs from the base statement of its family. The panel draws a line beside it, with a switch. The build compares the two statements and stops at a difference without a mark. A statement that differs in most places has no marks.
- The buttons above the name follow from equivalence and equal strength in `related`. Both records of a pair have to say the same.
- The build stops at an unknown or missing field, a word that is not allowed, a file that does not exist and a formula it cannot read, and names the record. `checks/badrecords.py` tests this.

The build writes each record as `data/principles/<code>.json` in the form of nested lists, which the panel turns into elements.

## Links to the repository on GitHub

`site/config.json` says whether the repository is public. Nothing else decides about the links.

- `"repo_public": false`: no file of a build has an address of the repository. The panels, the notes and the reading pages name its files without a link, and a page that does so says it at its foot. There is no mark beside the title. The build stops if such an address is left.
- `"repo_public": true`: the mark stands beside the title and leads to the repository. In the panel of a principle the name of each Lean theorem, of a bound or not, leads to its line, and "Data and files" leads to the page of the principle and to the Lean files. The guide and the key lead to the Lean packages as a whole. The names of files in notes and reading pages become links, and the foot of each page leads to its text.

Set it to `true` only after the repository has been made public on GitHub. Links name the branch `main`, so push first and build from a commit that is in `origin/main`. `checks/switched.py` tests each link against that commit: the file, the folder, the line with the theorem, the section. It fails if the commit is not in `origin/main`. Every run of the checks also builds the site with the other value in a temporary folder and tests it, so the switch can be turned at any time.

The address of the repository is the constant `GITHUB` in `build.py`. The scripts of the page get addresses from the data and never put one together.

The mark is `app/github.svg`: `mark-github-16.svg` from GitHub's icon set Octicons, release v19.15.0 of `primer/octicons`, MIT license (copyright GitHub Inc.). Its shape is unchanged. The one addition is `fill="#edeff1"`, the text color of the header, because a picture cannot take the color of the page. A build has the file only while the switch is on.

## Ticks on the map

A tick stands at an end of a bar whose bound is checked, by a second AI reader or in Lean. In `data/catalog.js` a range says so with `checked: "upper"` or `checked: "both"`. An end that rests on an unproved hypothesis (`conditional`) is hollow and has no tick. The checks compare each tick with the record: every main bound of that kind at that end has to be checked. Change both in the same commit. The list writes “draft” at each bound on paper without a tick.

## The glyph of a principle

`app/art.js` draws one glyph for each principle, the same in every view. `features()` collects what it shows from the entry, from the index of the records in `data/site.json`, and from two functions of `app/layout.js`. The drawing code judges nothing.

| mark | what it says | where it comes from |
|---|---|---|
| picture and its color | what the principle was drawn from: one of eight groups of cardinals and theories | `drawnFrom()`: back along `origins` in `data/catalog.js`, by the first line that leads to the entry, to a landmark. The groups are made of the families of `rows` |
| outline | the form of the statement: round Π⁰₁, square Π⁰₂, hexagon Π⁰₃, octagon from Π⁰₄, diamond for any other class, arch for none | `complexity.written` of the record |
| solid or open | from this project, or from the literature | an entry with a `status` is from the literature |
| sign at the lower corner | best support for any one bound. Tick: Lean. Dot: published, or checked by a second reader. Ring: draft, claimed or announced. No sign: none | `checked` of the bounds whose `status` is `proved` |
| scale at the right edge | the first bar that is no open question, strongest at the top, also when the map is turned. A cap has no lower end | `onScale()`: the `ranges` of the entry, measured in families |
| grey, with a broken outline | a model fragment | `nature` of the record |
| white spark | especially simple and beautiful | `beautiful` of the record |

Shape says everything that color says. The sign does not say that the exact strength is known. A new principle gets its picture from its line in `origins`; the checks stop if that line leads to no landmark. An idea there that is no entry needs a family in the table `ideas` of `app/layout.js`. No record has the field `beautiful` today, so no glyph has a spark and the key does not mention it. The field is a judgement by the project's criteria, with its reason. Once a record has it, the spark, its line in the key and the reason in the panel appear by themselves.

The key explains the marks, with the lines of `glyphKey()` in `app/art.js`. The word for a shape that `data/catalog.js` and `data/literature.js` give each principle is older and is not drawn any more. The code only uses it to tell a principle from a landmark.

## The filter by the form of a statement

The row above the map and the list has one button for each class among the entries of that view and source, made from the records. Each button hides or shows its class, like the buttons for the evidence. When the last one goes off, all come back. With Shift only the pressed class stays. "All" brings every class back.

The tenth part of an address names the hidden classes, such as `p01,s11`, or `-`. An address without it uses the last choice, kept as `cardinals:hiddenClasses`. So a class that is new in the data is shown. An address, a link or the search can ask for an entry of a hidden class: the class is then shown again. The search and the view Literature are not filtered.

## Publish a source

Put the file in the repository, then set its row in `data/source-map.json`:

    "rw": { "public_path": "principles/rw/note.md", "status": "draft" }

Add `"entry": "RW"` to name the entry that the note belongs to. The build makes a typeset page `note/<id>.html`, with the status under the title. The foot says who wrote the text, when it was copied and what was changed, without the branch and the path of the original, and gives a longer status in full. Links between notes lead to these pages. In `data/site.json` its address is `page`. Every mention of the source in the atlas leads there. The build reads the text from that file, so there is no second copy to keep in step. The file must open with its provenance paragraph (`> **Provenance.** ...`), in the form of the other files; the build stops at any other form. If that paragraph names another branch, commit or path than `data/sources.json`, the foot says that the entry was written from another version. While `public_path` is `null`, the atlas names the source with "(not yet published)" and the build contains no text for it. Use these status words: draft, Lean-checked, checked by a second reader, open, refuted, retracted.

A reading page is made from its Markdown file under `literature/`. Without that file its links are hidden. Links to other files of this repository follow the switch described above. A formula that cannot be typeset is shown as TeX, and the build prints a note. The checks allow at most 30 of them in all pages, and no other TeX in the text.

## Formulas

Write LaTeX between dollar signs: `$\kappa\to(\alpha)^{<\omega}_2$` inside a line, `$$...$$` for a formula on a line of its own. `\(...\)` and `\[...\]` do the same. For a real dollar sign write `\$`. Code between backquotes is left alone.

| where | what works |
|---|---|
| notes and reading pages (Markdown files) | all of it |
| the texts of `data/principles/<code>.json` | all of it. In JSON each backslash is written twice: `"$\\kappa$"` |
| the text of an item in `data/news.js` | all of it, also with each backslash twice. Its title is plain text |
| the other files in `data/` | nothing. Their texts also appear in tooltips and in the search. Write characters such as Σ₁. The build stops at a formula |

KaTeX 0.19.1 (MIT license, https://katex.org) typesets the formulas. It is the one library from outside. It lies in `vendor/katex/`, where `PROVENANCE.md` says where it came from. It runs on the computer that builds the site, in one child process: `deno` without any permission, or `node` allowed to read only the files it needs. The visitor's browser gets finished MathML. It loads no script, font or style sheet of KaTeX.

`latex.py` does not copy what KaTeX returns. It reads it as XML and writes out again only the elements and attributes that it knows. So `style` attributes, scripts, links and colors cannot pass. It also fits the result to browsers: blackboard, script and bold letters become characters of their own, table cells get classes of `app/math.css`, and a long formula inside a line may break after a relation sign.

- KaTeX runs in strict mode without trust. `\href`, `\includegraphics`, `\color`, `\smash` and `\cancel` are refused. So is an automatic number, as in `\begin{equation}`: write `\tag{1}` in a `$$...$$` formula.
- A formula that is refused goes to `texmath.py`. If that cannot read it either, a page shows its source, and in a record or in the news the build stops. At the end the build prints how many formulas each of them set, and the reason for each refusal.
- In notes and reading pages every formula keeps its LaTeX source in an `<annotation>`, which browsers do not show but programs can read. The check for TeX left in a text leaves these annotations out, so it still finds a formula that was not typeset. The records and the news have no annotations.

## The checks

`checks/run.py` starts the preview and runs these checks. The first and the third also run on the second build, which has the other value of the switch for GitHub.

- `routes.py`: every file, byte for byte, with the exact headers and types. Paths outside the folder and other methods are refused. Sources, links and sections agree.
- `switched.py`: the links to the repository on GitHub, as described above, and the second build.
- `badrecords.py`: the build refuses records that break a rule.
- `formulas.py`: the files of KaTeX agree with `SHA256SUMS`, commands that could bring in a link, a style or a script are refused, and the four kinds of delimiters work.
- `atlas.mjs`: the built scripts with a stand-in for the browser page. It tests the data, every entry, grouping, filters, dialogs, news and panels.
- `laver.py`: two finite tests on small Laver tables.
- `browser.mjs`: Chrome visits every view and entry and reports errors, policy violations and outside requests. It also looks for formulas that are cut off and pages wider than the window, at 1440 and 414 pixels. Then it opens every view as a first visit on screens from 360 to 3440 pixels wide, with touch below 1024, and looks for missing cardinal names, overlaps and small touch targets. It tests the panel of ten principles at every width, and the way to the part on Lean, and with the panel dragged to its largest and smallest. At 360, 1280 and 1440 pixels it tests all of them, at 1280 also beside the open news, and no formula may need a scroll there. It opens the address of every principle in capital and in small letters, and on phones it presses the strip after a first visit to see that the definition comes into view. It opens sources from the panel, the news and Origins and goes back, and it looks at the mark and the links to GitHub in both builds at every width. These tests only report, unless the table `enforced` in the file names them: then a miss makes the run fail. The result is `BROWSER.md` in the build folder, with a summary at the end of `SECURITY.md`. Skip it with `--no-browser`.

Run `tools/check.py` as well before a push.

## What must never be added

- Inline scripts, event handler attributes, `style` attributes, `<base>`, forms or frames in HTML. Setting `element.style.x` from a script is fine.
- `eval`, `new Function`, `innerHTML`, service workers, cookies.
- Anything loaded from another server: scripts, fonts, images, analytics, widgets.
- Absolute addresses for our own files. The site must work under any folder.
- Storage keys without the prefix `cardinals:`. It keeps the atlas's keys apart from any others on the same host.
- Links to a folder without a slash at the end, or to a folder without `index.html`: the server answers neither.
- File types other than html css js mjs json svg png jpg webp woff2 txt md pdf ico. Names start with a letter or digit and use only letters, digits, dot, underscore and dash.
- Private material: see `AGENTS.md`.

`build.py` refuses most of these.
