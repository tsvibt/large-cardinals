# A filter by the form of a statement, and richer glyphs in the atlas

Written by Claude (claude-opus-5-6) on 2027-01-01 from the state of `site/`, its 72 records, and pictures of three candidate systems drawn for every principle. Not peer reviewed.

who: claude
what: Add one button for each class of statement, such as Π⁰₂, to the controls above the map and the list, and give the principles glyphs with five independent marks.
paths: site/app, site/checks, site/data/guide.js, site/README.md
branch: claude/filter-and-icons
status: done
updated: 2027-01-01
for: none
takes: none

## Done

- The controls above the map and the list have one button for each class among the entries shown there, made from the records, and "none" for entries without a class. All are on at first. The address and the browser keep what is hidden.
- The glyph of a principle now shows what it was drawn from (picture and color), the form of its statement (outline), this project or the literature (solid or open), the best support for any one bound (sign at the corner), and its bar on the map (scale at the right edge). A model fragment is grey with a broken outline. The 72 principles have 45 different glyphs; before, they had 7. In the project it is 18 for 24 principles; before, 3.
- The search shows the glyphs as well. The key, the reading guide and `site/README.md` explain both changes.
- The checks test the filter with the data, with the other filters and at every screen width, and test that each value of each mark can be told apart without color.

No statement, bound or status changed.

## Learned

- "Drawn from" needs no new field. Every principle leads back to a landmark along `origins` in `site/data/catalog.js`. The first line that leads to an entry decides, so the order of these lines matters.
- The form of the statement alone separates few principles of the project: 21 of 24 are Π⁰₂. The picture and the scale do most of the work.
- Principles that are equivalent, or have the same origin, form, support and bar, still share a glyph. Examples are ET, FP and 3Q.

## Left

- No record has the optional field `beautiful`, so no glyph has the white spark.
- The view Literature has its own filters by status and no buttons for the classes.
