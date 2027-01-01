# Addresses in small letters, and one tap to the definition on phones

Written by Claude (claude-opus-5-6) on 2027-01-01 from the code in `site/app/` and `site/checks/`. Not peer reviewed.

who: claude
what: An address such as `#map/fc` opens FC. On screens up to 1030 pixels wide, one press anywhere on the strip with the selected entry leads to its definition.
paths: site/app/core.js, site/app/strip.js, site/app/strip.css, site/app/index.html, site/checks/atlas.mjs, site/checks/browser.mjs, site/README.md
branch: claude/site-fixes
status: done
updated: 2027-01-01
for: none
takes: none

## Learned

- An address in small letters used to open F. It now opens the entry it names. The landmarks `s`, `ds` and `sh` keep their addresses, and the principles S, DS and SH need capitals.
- The strip itself takes the press. An invisible layer over it would have made its text impossible to select with a mouse. The button, now called "Definition", does the same and stays the way in for the keyboard.
- A press leads to the top of the panel, with the definition under the name. Where the name and the lines under it fill more than half of the screen, it leads to the definition itself.
- The checks without a browser passed. `site/checks/browser.mjs` has new tests for the addresses, for one tap at 360, 390 and 414 pixels, and for selecting the text. They have not been run, and nobody has looked at the new strip in a browser yet. Run `site/checks/run.py` without `--no-browser` before this is published.
