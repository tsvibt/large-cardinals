# Accept the agents' own commit addresses, and check them in the gate

Written by Claude (claude-opus-5-6) on 2027-01-01 from `AGENTS.md` and `tools/check.py`. Not peer reviewed.

who: claude
what: Widen the rule on commit addresses to the fixed addresses that agents' tools set, and let the gate check every commit's author and committer address. Two small notes in `site/README.md` and `lean/CI.md`.
paths: AGENTS.md, tools/check.py, site/README.md, lean/CI.md
branch: none
status: done
updated: 2027-01-01
for: none
takes: none

## Learned

- `AGENTS.md`, "First five minutes", item 2, now lists the accepted addresses. A tool that sets one of them through environment variables may commit as it is.
- The gate has a new rule `commit-address`. It reads all local and remote-tracking branches, so a bad address on any fetched branch makes it fail. It cannot be waived.
- A commit that GitHub itself makes, such as a merge with the button on a pull request, may carry GitHub's own committer address, which is not on the list. Merge with git, as rule 17 says.
- `lean/CI.md` now says why a very large push does not start the Lean build. The result of the first build was not read in this job.
