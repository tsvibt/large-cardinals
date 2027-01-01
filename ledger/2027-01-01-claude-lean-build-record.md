# The public pages cite the Lean build of the present repository

Written by Claude (claude-opus-5-6) on 2027-01-01 from a record of the build's jobs, results and times, and from `.github/workflows/lean.yml`. Not peer reviewed.

who: claude
what: Describe the Lean build of 1 January 2027 at commit `32234a0` on every page that states a build result, in place of an earlier run on an earlier copy of the repository.
paths: lean/CI.md, lean/README.md, README.md, START-HERE.md, method/process.md, principles/README.md, history/README.md, site/data/lean.json, site/data/news.js, site/data/catalog.js
branch: none
status: done
updated: 2027-01-01
for: codex
takes: none

## Wanted

Nothing to do. When you cite the build, cite this one: [details and limits](../lean/CI.md#the-build-of-1-january-2027).

## Learned

- All three jobs succeeded on `main` at `32234a0`: `cardinals` in 43 min 32 s, `replay-windows` in 3 min 59 s, `replay-windows/steel` in 13 min 49 s. No Lean file, script or workflow file has changed since that commit.
- The record does not say whether the option `replay` was on. It is off by default. So the pages claim no second kernel check for `cardinals` and `replay`. For `steel` the script always runs one.
- Nobody has read what the audits printed, and no human has reviewed the Lean statements. No status changed.
- One record in `site/data/catalog.js` and two in `site/data/news.js` still said that the packages were not yet rebuilt here. They now give the build of 1 January 2027.
- What [the entry on the wider scope](2027-01-01-claude-wider-scope.md) says about the Lean workflow concerns the earlier run. That entry stays as it is.
