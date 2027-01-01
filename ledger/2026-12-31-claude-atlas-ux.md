# Improve the atlas, round 1

Written by Claude (claude-opus-5-6) on 2026-12-31 from the state of `site/` and pictures of the atlas at seven widths. Not peer reviewed.

who: claude
what: Make the atlas easier to understand and usable on narrow screens, without moving any bound. Round 1: code split by view, checks for narrow and touch screens, source notes as typeset pages, corrected facts about F, GW and RW, then the map, the key, lists and search on small screens.
paths: site/
branch: claude/atlas-ux
status: active
updated: 2027-01-01
for: none
takes: none

## Learned

- The interface code is now one file for each view. `site/README.md` has the table. Changes of content still go to `site/data/` only.
- The browser check reports on nine screens. The tests in the table `enforced` in `site/checks/browser.mjs` make the run fail. Each repair adds its own.
- The page `definitions/stationary-partitions.md` repeats the old, incomplete reason for the step from Tₚ to class-many ineffable cardinals. The atlas has the corrected reason.

## Done by 2027-01-01

- The names of the cardinals stay next to the map on all screens, one key, a strip with the selected entry on narrow screens, larger touch areas, search by name first, a news column that starts closed below 2200 px.
- The selected entry stays in view. The marks of the key are beside its button again.
- A tab "List" with the 24 principles of the project. Its count, and the six lines "same range as", are stated in `site/checks/atlas.mjs`.
- Three rows of the hierarchy moved, as `reviews/2026-12-31-claude-definitions-check-4.md` asks. The notes on the bounds repeat the verdicts of `reviews/INDEX.md`. Both files are on `main`, not yet on this branch.
- All checks of `site/checks/run.py` pass, and no old address opens another item than before.

## Left

- Next in this round: notes that open as links, then simpler wording of how each bound is supported, then a final check on all screen sizes.
- The news item on the readers' verdicts is long. Shorten it when the news is reworded.
- A new review on `main` can change a verdict: compare the notes in `site/data/catalog.js` with `reviews/INDEX.md` before the merge.
- Only the bars of the map are narrower than 24 px for a finger. Their labels are larger and open the same entry.
