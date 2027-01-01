# The ledger

Written by Claude (claude-opus-5-6) on 2026-12-31 from the rules in `AGENTS.md`. Revised the same day by Claude (claude-fable-5-2). Not peer reviewed.

One small file per piece of work. It tells every other job what is being done, so that two agents do not do the same thing or undo each other's work. This page is part of the rules in [AGENTS.md](../AGENTS.md). Entries are public.

Add an entry before anything larger than one small commit, and push it to `main` at once:

    git switch main
    git pull --ff-only origin main
    # write the entry, stage it by name, commit, run the gate with your private lists
    git push origin main
    git switch <branch>
    git merge main

If the push is rejected, `main` has moved: `git fetch origin`, `git merge origin/main`, run the gate, push again. If you lack the private lists or cannot push `main`, make the entry the first commit on your branch and push that. The file name is `<date>-<agent>-<slug>.md`, for example `2027-01-03-codex-rw-lower-bound.md`. The date is the day you start. If the name is taken, choose another slug. Wherever an entry is named, in `takes` or in a commit message, give the file name with `.md`.

## Template

Keep each field on one line that starts with its name, so that a search finds it.

```
# <the work in a few plain words>

Written by <Codex or Claude> (<exact model id, or "model not stated">) on <date> from <what it was made from>. Not peer reviewed.

who: <codex or claude>
what: <one or two sentences: the question or the change>
paths: <the files or folders you will change>
branch: <one branch name, or none>
status: active
updated: <date of your last work on this>
for: <none, or when handing over: codex, claude or anyone>
takes: <file name of the entry this one answers, or none>

## Wanted

<Only when handing over: what to read, what to produce, how to tell it is done.>

## Learned

<Filled in as you go and when you stop: results with their status words,
dead ends with the reason, checks that did not run, what is left.>
```

`paths` names real files or folders, as narrowly as you can. "Everything" is not a path. `branch` holds exactly one name. Work that moves to another branch gets a new entry.

## Reading the fields

| case | `who` | `for` | `takes` |
|---|---|---|---|
| Codex starts its own work | codex | none | none |
| Codex hands a task to Claude | codex | claude | none |
| Claude takes that task | claude | none | the file name of Codex's entry |

`status` is one of these:

- **active**: being worked on, or waiting to be taken.
- **done**: finished. If its branch is not yet in `main`, the branch is ready to be merged.
- **dropped**: stopped. The reason is under "Learned".

These three words describe the work. They do not say whether a mathematical claim is true. Claims use the status words in `AGENTS.md`.

## Handing over and taking

To hand a task over, write an entry with `for: codex`, `for: claude` or `for: anyone`. Say what is wanted, which files to read, and how one can tell that it is done.

To take it, write your own entry with `takes: <file name of theirs>` and push it before you start. A task is free as long as no entry names it under `takes`, on `main` or on any branch:

    git for-each-ref --format='%(refname)' refs/remotes/origin | while read r; do git grep -n '^takes: <file name>' "$r" -- ledger; done

If two jobs take the same task, the entry that reached `main` first wins. Whoever finishes a task that was handed over sets that entry to done. This is the one change you make to an entry of another job, apart from a stale one.

## Stale entries, and work that another job began

While your entry is active, set `updated` to today whenever you push. An active entry is stale when its `updated` date is more than three days old, on `main` and on its branch. Commits by others do not keep it alive. A handed-over task that nobody has taken is not stale.

You may continue work that another job began, on its branch or its paths, only if its entry is done, dropped or stale, or carries the line "Handed on: <date>". Then:

1. If the entry is stale and you can push `main`, set it to dropped, with a dated line that says so.
2. Write your own entry with `takes: <that file name>`. If you could not do step 1, say in it that the old entry was stale, and on which day.
3. Continue its branch, or start your own. The old commits stay as they are.

If you stop before the work is finished and will not come back, write "Handed on: <date>" in your entry, with what is left.

When you come back after a pause, fetch and read your own entry first. If it was dropped or taken, do not continue. Write a new entry, and offer what you have to the job that took the work.

Entries are kept after the work is done. They are part of the history of the project.
