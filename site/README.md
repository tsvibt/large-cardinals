# The atlas as a static site

The atlas was built by OpenAI Codex (GPT models) with a small local server. Claude (claude-opus-5-6) turned it into static files on 31 December 2026 and wrote this page. Nothing here is peer reviewed.

## Build and preview

    python3 site/build.py --stamp 2026-12-31b
    python3 tools/preview.py ../deploy/builds/2026-12-31b
    python3 site/checks/run.py ../deploy/builds/2026-12-31b

Run these from the root of the repository. The build writes `site/` (the files to upload), `MANIFEST.sha256` and `SECURITY.md` into `deploy/builds/<stamp>/` beside the repository. Use `--out` for another folder. The same inputs and stamp give the same bytes.

The preview listens on this computer only and prints its address. It refuses what the web server refuses and sends the same file types and headers. It is not required: a build is plain static files, so any static file server on your own computer shows it too. `tools/preview.py` only adds the production headers.

Only the Python standard library is used, plus the `markdown` module for the reading pages. The checks need `deno` and Google Chrome.

## Where things go

| place | content |
|---|---|
| `app/` | interface code and style sheets, no content |
| `app/core.js`, `base.css` | shared pieces: building elements, the address, saved settings, what Escape closes; colours, header, buttons, dialogs |
| `app/bar.js`, `bar.css` | tabs, the row of controls above the chart, and the key, which explains every mark of the map once and is closed at first |
| `app/map.js`, `map.css` | the strength map, with its row and column sizes |
| `app/principle.js`, `principle.css` | the panel of a principle: one column with the header, the definition, the strength bounds, the related principles, and folds for the rest |
| `app/record.js` | loads the record of a principle, builds its text from a fixed list of elements, and makes the same from the older data for a principle without a record |
| `app/selection.js`, `selection.css` | the panel of a landmark. It hands a principle to `principle.js` |
| `app/math.css` | formulas, in the atlas and in the reading pages |
| `app/strip.js`, `strip.css` | the selected entry in short, over the chart on screens up to 1030 px wide |
| `app/list.js`, `list.css` | the list of the project's principles: a table, or cards where the list is narrow |
| `app/implications.js`, `origins.js`, `library.js`, `news.js`, `lists.css` | the other views, and the news: closed at first at every width, a column behind a tab at the right edge, and a page of its own up to 1030 pixels |
| `app/dialogs.js` | source notes, reading guide, search, and the hover text |
| `app/app.js` | starts the atlas and draws it again when the address changes |
| `data/catalog.js` | landmarks (`rows`), principles, origins, and the table of references |
| `data/hierarchy.js`, `data/implications.js`, `data/archive.js`, `data/local.js` | more landmarks, the proved comparisons between them, older comparisons |
| `data/principles/<code>.json` | the record of one principle: statement, bounds, relatives, history, sources and reviews. `data/principles/README.md` explains the fields |
| `data/lean.json` | what the site says about the Lean builds. It has to agree with the lines `CI:` in `lean/README.md` |
| `data/literature.js` | entries from the literature, with their status |
| `data/details.js` | extra notes, comparisons and labels for single entries |
| `data/news.js`, `data/guide.js` | the news column and the reading guide |
| `data/sources.json` | one record for each source note: label, title, branch, commit, path |
| `data/source-map.json` | where the public copy of each source is, and its status |
| `data/pages.json` | the reading pages and their Markdown files under `literature/` |
| `records.py` | checks the records and typesets them. `build.py` calls it |
| `texmath.py` | turns the TeX in reading pages, notes and records into MathML |

The style sheets load in the order base, bar, map, math, selection, principle, strip, lists, list, and a later one wins over an earlier one of equal weight. In `app/`, `core.js` imports none of the view files. `layout.js`, `relations.js`, `inference.js`, `art.js`, `panels.js` and `zoom.js` hold the arrangement of the map, the arrows, the computed implications, the drawings, the dividers and the page zoom.

## Add a principle

1. Add an object to `principles` in `data/catalog.js`. Copy the shape of a neighbour. `top` and `bottom` in a range are ids of landmarks.
2. Add at least one line to `origins` in the same file. The checks ask for it.
3. Add the source to `data/sources.json`, and a row to `data/source-map.json`. Ids use letters and digits only.
4. Write its record (next section). Without one the panel shows the bounds of `data/catalog.js`, and the line "Statement not yet written up here." where there is no statement.
5. Add a news item to `data/news.js` if it is news.

The field `summary` of an entry is one sentence about it. No page shows it, and the checks look for it in every view.

Each item of the news has an address, `#news/<day>-<first six words of its title>`. The build makes it from the title, so a new title gives a new address and old links open the news at the top. The build stops if two items get the same one.

Some checks state exact counts, for example the number of groups on the default map. Change those numbers in `checks/atlas.mjs` when the content changes, after looking at the map.

## The record of a principle

The panel shows what stands in `data/principles/<code>.json`. The name of the file is the code in small letters, with `-plus` for a plus sign. Copy a neighbour and read `data/principles/README.md`.

- The texts are Markdown with TeX between dollar signs. No HTML, no headings, no web addresses: a link to the literature is a key of `references` in `data/catalog.js`, and a link to a file is its path in this repository.
- A bound names its landmark by the id of a row on the map. Its status words are checked: only a bound with a Lean theorem can say "Lean-checked", and the build looks for that theorem at the named line.
- The bars on the map still come from `data/catalog.js` and `data/literature.js`. Change both in the same commit. The checks fail when an end of a bar is not a bound of the record.
- The buttons above the name follow from equivalence and equal strength in `related`. Both records of a pair have to say the same.
- The build stops at an unknown or missing field, a word that is not allowed, a file that does not exist and a formula it cannot read, and names the record. `checks/badrecords.py` tests this.

The build writes each record as `data/principles/<code>.json` in the form of nested lists, which the panel turns into elements. Files of the repository get a link to GitHub only when `site/config.json` says `"repo_public": true`. Until then the panel names them without a link.

## Publish a source

Put the file in the repository, then set its row in `data/source-map.json`:

    "rw": { "public_path": "principles/rw/note.md", "status": "draft" }

The atlas then links to the file on GitHub and shows its text. Add `"entry": "RW"` to name the entry that the note belongs to. The build also makes a typeset page `note/<id>.html`, with the status under the title and the provenance in plain words at the foot. Links between notes lead to these pages. In `data/site.json` its address is `page`. The build reads the text from that file, so there is no second copy to keep in step. The file must open with its provenance paragraph (`> **Provenance.** ...`), which is shown with the text. If that paragraph names another branch, commit or path than `data/sources.json`, the dialog names both versions. While `public_path` is `null`, the atlas says "source text not yet published" and the build contains no text for it. Use these status words: draft, Lean-checked, checked by a second reader, open, refuted, retracted.

A reading page is made from its Markdown file under `literature/`. Without that file its links are hidden. Links to other files of this repository go to GitHub. A formula that `texmath.py` cannot read is shown as TeX, and the build prints a note. The checks allow at most 30 of them in all pages.

## The checks

`checks/run.py` starts the preview and runs five checks.

- `routes.py`: every file, byte for byte, with the exact headers and types. Paths outside the folder and other methods are refused. Sources, links and sections agree.
- `badrecords.py`: the build refuses records that break a rule.
- `atlas.mjs`: the built scripts with a stand-in for the browser page. It tests the data, every entry, grouping, filters, dialogs, news and panels.
- `laver.py`: two finite tests on small Laver tables.
- `browser.mjs`: Chrome visits every view and entry and reports errors, policy violations and outside requests. It also looks for formulas that are cut off and pages wider than the window, at 1440 and 414 pixels. Then it opens every view as a first visit on screens from 360 to 3440 pixels wide, with touch below 1024, and looks for missing cardinal names, overlaps and small touch targets. It tests the panel of six principles at every width, and with the panel dragged to its largest and smallest. At 360 and 1440 pixels it tests all of them. These tests only report, unless the table `enforced` in the file names them: then a miss makes the run fail. The result is `BROWSER.md` in the build folder, with a summary at the end of `SECURITY.md`. Skip it with `--no-browser`.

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
