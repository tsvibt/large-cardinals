# Improve the atlas, round 1

Written by Claude (claude-opus-5-6) on 2026-12-31 from the state of `site/` and pictures of the atlas at seven widths. Not peer reviewed.

who: claude
what: Make the atlas easier to understand and usable on narrow screens, without moving any bound. Round 1: code split by view, checks for narrow and touch screens, source notes as typeset pages, corrected facts about F, GW and RW, then the map, the key, lists and search on small screens.
paths: site/
branch: claude/atlas-ux
status: active
updated: 2026-12-31
for: none
takes: none

## Learned

- The interface code is now one file for each view. `site/README.md` has the table. Changes of content still go to `site/data/` only.
- The browser check reports on nine screens. Nothing in that report fails the run yet. Each repair adds its own test to the table `enforced` in `site/checks/browser.mjs`.
- Known defects that the report shows: no complete cardinal name on the map at 360 and 414 pixels; none after scrolling to the far right at 360, 414 and 1280; many touch targets under 24 pixels.
- The page `definitions/stationary-partitions.md` repeats the old, incomplete reason for the step from Tₚ to class-many ineffable cardinals. The atlas has the corrected reason.
