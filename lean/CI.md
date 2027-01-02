# How the Lean packages are built in the open

Written by Claude (claude-opus-5-6) on 2026-12-31 from the scripts and guides in this folder, the workflow file, and the public release pages and source files of the tools named below. Not peer reviewed.

Updated on 2027-01-01 by Anthropic Claude (model claude-opus-5-6) from a record of the build of that day: its jobs, results and times.

The workflow [lean.yml](../.github/workflows/lean.yml) asks GitHub Actions, GitHub's build service, to build the Lean packages on a clean machine. **On 1 January 2027 it built `main`, and all three jobs succeeded** ([details and limits](#the-build-of-1-january-2027)). Nothing on this page raises the status of a theorem. The build state is kept in [README.md](README.md#build-state).

## Finite reductions on 2 January 2027

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `98842fc4` and their build records. Not peer reviewed.

[GitHub Actions](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227) checked `98842fc4` on `codex/lean-upper`. All three jobs passed. The Steel job included kernel replay. The other two used the normal push settings. Only the formal statements under their written hypotheses have been checked.

- [cardinals](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227/job/165028227842) ran for 23 minutes 21 seconds.
- [replay-windows/steel](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227/job/165028227996) ran for 8 minutes 4 seconds.
- [replay-windows](https://github.com/tsvibt/large-cardinals/actions/runs/53288790227/job/165028228025) ran for 2 minutes 17 seconds.

## Upper bounds and a finite derivation on 2 January 2027

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `d76841c3` and their build records. Not peer reviewed.

[GitHub Actions](https://github.com/tsvibt/large-cardinals/actions/runs/53282586395) checked `d76841c3` on `codex/lean-upper`. All three jobs passed. The Steel job included kernel replay. The other two used the normal push settings. Only the formal statements under their written hypotheses have been checked.

- [replay-windows/steel](https://github.com/tsvibt/large-cardinals/actions/runs/53282586395/job/165008476830) ran for 7 minutes 32 seconds.
- [replay-windows](https://github.com/tsvibt/large-cardinals/actions/runs/53282586395/job/165008476983) ran for 2 minutes 12 seconds.
- [cardinals](https://github.com/tsvibt/large-cardinals/actions/runs/53282586395/job/165008477119) ran for 23 minutes 7 seconds.

## The build of 2 January 2027

Updated by Codex (GPT-6) on 2027-01-02 from the Lean sources at `a170965d` and their build records. Not peer reviewed.

GitHub Actions ran on the [proof commit](https://github.com/tsvibt/large-cardinals/actions/runs/53242140988) `a170965d` on `codex/lean-arrows-words`. The Lean sources, scripts and package pins on this page are the ones tested there.

- [cardinals](https://github.com/tsvibt/large-cardinals/actions/runs/53242140988/job/164879700048) passed in 28 minutes 19 seconds.
- [replay-windows](https://github.com/tsvibt/large-cardinals/actions/runs/53242140988/job/164879699830) passed in 2 minutes 16 seconds.
- [replay-windows/steel](https://github.com/tsvibt/large-cardinals/actions/runs/53242140988/job/164879699667) passed in 10 minutes 27 seconds.

The focused checks include Greedy Words, fourth-mark Arrows, the stage union and the direct translation. The Steel check includes kernel replay. The other two builds used the normal push settings without optional replay. Steel's [preparation script](replay-windows/steel/prepare.sh) expands one proof of list inclusion under its pinned compiler. It leaves the parent source untouched.

<a id="the-first-run"></a>

## The build of 1 January 2027

The run was started by hand on 1 January 2027 on `main`, at commit `32234a0`. All three jobs ended with success.

| job | package | result | time |
|---|---|---|---|
| `cardinals` | `cardinals` | success | 43 min 32 s |
| `replay-windows` | `replay` | success | 3 min 59 s |
| `replay-windows/steel` | `replaySteel` | success | 13 min 49 s |

An earlier run on the same day, on an earlier copy of the repository, also succeeded in all three jobs.

From commit `32234a0` up to this update, no Lean file, build script or workflow file changed, only this page and [README.md](README.md).

**What "built" means here.** The three packages compile on a clean machine with the pinned versions of Lean and of the libraries. The audit steps of the workflow also succeeded: examples and audits of the axioms used, and for `cardinals` its focused audit scripts as well. For `steel`, the script also runs `leanchecker` on `ReplaySteel`, so the proofs there went through the kernel again.

**What it does not mean.**

- No second kernel check is claimed for `cardinals` and `replay`. It needs the option `replay`, which is off unless the person who starts the run turns it on. The record of this run does not mention the option.
- No human has reviewed the Lean statements. The build says nothing about whether they mean what the prose says. AI readers compared some of them with the prose ([reports](../reviews/INDEX.md)).
- Nobody has read what the audits printed. This page was written from a record of the jobs, their results and their times.

## When it runs

- On a push to any branch, if a file under `lean/` or the workflow itself changed. Changes to `.md` files alone do not start it, because they cannot affect a build.
- By hand, with "Run workflow" on the Actions page. The option `replay` adds a second check of every compiled module by `leanchecker`, a program that comes with Lean and runs each proof through the kernel again.

**A very large push does not start it by itself.** When a workflow has path filters, as this one has, GitHub looks at only the first 300 changed files of a push. If none of those matches, the workflow does not start. The first push of this repository, with about 2,500 files, was such a case. After such a push, start the workflow by hand (`workflow_dispatch`). Later pushes that change `lean/` and have fewer than 300 changed files start it by themselves.

It does not run on pull requests. A newer push to the same branch cancels the older build. Manual runs are cancelled only by newer manual runs on the same branch.

## The three jobs

There is one job for each of the two packages, and a third for the package nested in `steel/`.

| job | folder | Lean version | time limit |
|---|---|---|---|
| `cardinals` | [cardinals/](cardinals/README.md) | 4.37.1 | 350 minutes |
| `replay-windows` | [replay-windows/](replay-windows/README.md) | 4.37.1 | 240 minutes |
| `replay-windows/steel` | [replay-windows/steel/](replay-windows/steel/README.md) | 4.37.0-rc1 | 350 minutes |

**`cardinals`**

1. Check out the repository.
2. Run [check.sh](cardinals/check.sh). It downloads Lean, verifies the archive's SHA-256 digest (a fingerprint of the file), and fetches compiled Mathlib files. It then builds through [reflection-lake.sh](cardinals/reflection-lake.sh), with warnings as errors, and runs the examples and the main axiom audit. The wrapper is needed because a plain `lake build` is reported to run out of memory in Foundation. It builds a private copy of Foundation with two proof lines changed and no statement changed.
3. Run the 29 focused scripts `check-*.sh`, without `--replay`. All of them run even if one fails. The job then fails and names the failures.

**`replay-windows`**

1. Check out the repository and install elan, Lean's version manager.
2. Let elan download the Lean version in `lean-toolchain`, and let Lake, Lean's build program, download the dependencies in `lake-manifest.json`.
3. Fetch the compiled Mathlib files that the sources import.
4. Run [check.sh](replay-windows/check.sh): build with warnings as errors, examples, axiom audit.

**`replay-windows/steel`**

The same steps, with its own [check.sh](replay-windows/steel/check.sh). That script always includes the `leanchecker` check. The job is separate because this package has another Lean version and other dependencies. It compiles the parent's `Replay` files again under its own version.

The JavaScript check `replay-windows/check-swap.mjs` is not Lean and is not run.

## Action and tool pins

Looked up on 2026-12-31 through GitHub's public API (`api.github.com/repos/<owner>/<name>/releases` and `/git/ref/tags/<tag>`).

| what | version | pin | released |
|---|---|---|---|
| [actions/checkout](https://github.com/actions/checkout/releases/tag/v7.0.1) | v7.0.1 | commit `3d3c42e5aac5ba805825da76410c181273ba90b1` | 2026-07-20 |
| [elan](https://github.com/leanprover/elan/releases/tag/v4.5.0), Linux x86-64 archive | v4.5.0 | SHA-256 `797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4` | 2026-11-30 |

`actions/checkout` is the only action used. Both pins were more than 14 days old on that date. The elan digest is the one GitHub's API reports for the file. The archive was not downloaded to compare.

**Why not the Lean project's own action.** [leanprover/lean-action](https://github.com/leanprover/lean-action) was considered. Its newest release, v1.8.0 of 2026-12-19, was 12 days old. The one before, v1.7.1 of 2026-11-06 (commit `ba3fdfe5c4476c925da13bf11a005ddb47e47aee`), is old enough but does not fit:

- It installs elan by running a script from the moving `master` branch of elan. Pinning the action does not pin that script.
- Its build step is `lake build`. These packages need their own scripts.

The workflow uses the other method in [elan's README](https://github.com/leanprover/elan/blob/v4.5.0/README.md): take a release, unpack it, and run the installation program inside. Here the release is fixed and its digest is checked first.

## Permissions

- The workflow's token can only read the repository's contents.
- It uses no secrets, and the checkout does not leave the token on disk for later steps.
- It stores no cache and uploads nothing. Every run starts from nothing, so a result never depends on an earlier run.

## What it downloads

| what | from | how it is fixed |
|---|---|---|
| Lean 4.37.1 for `cardinals`, 661 MB | github.com, releases of leanprover/lean4 | SHA-256 in `check.sh`; equal to the digest GitHub's API reports |
| Lean 4.37.1 and 4.37.0-rc1 for the other jobs, about 660 MB each | the Lean project's release servers, through elan | version only |
| elan | github.com, releases of leanprover/elan | SHA-256 in the workflow |
| sources of Mathlib and all other dependencies | github.com, with Git | commit ids in each `lake-manifest.json` |
| compiled Mathlib files | `cache.mathlib.org`, the address in the source of both pinned Mathlib versions | file names derived from hashes of the sources |

Main dependencies, with the dates of the pinned commits:

| dependency | used by | commit | commit date |
|---|---|---|---|
| Mathlib v4.37.1 | `cardinals`, `replay-windows` | `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` | 2026-12-18 |
| [Foundation](https://github.com/FormalizedFormalLogic/Foundation) | `cardinals` | `b06643305a1cda8dd449c35a9fc52301b16970ca` | 2026-12-27 |
| Mathlib v4.37.0-rc1 | `steel` | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` | 2026-11-19 |
| [lean4-steel2009](https://github.com/vltanh/lean4-steel2009) (DerivedModel) | `steel` | `ccfb972cc40da8130a08e8a6a4b03bd5ccec3346` | 2026-12-27 |
| [lean4-set-model](https://github.com/vltanh/lean4-set-model) (SetModel) | `steel` | `97f30e797e9c23e4ecc1b9fd7629b1ab41ae0296` | 2026-12-26 |

The smaller inherited packages are also pinned to one commit each in the manifests.

## Risks

- **Young dependencies.** Foundation and the two libraries by vltanh were pinned at commits 4 to 5 days old on 2026-12-31, and Mathlib v4.37.1 at 13 days. Lean 4.37.1 itself was released on 2026-12-17, 14 days before. These pins came with the imported packages. They were not changed here.
- **Third-party code runs during the build.** Lean can execute code while it compiles, so a dependency could do what it likes on the temporary build machine. The pins fix what runs. The read-only token and the absence of secrets limit what it could reach. The dependencies' code was not reviewed. For the two vltanh libraries and Foundation only the package configuration was read, and it declares no install script.
- **The third-party sources may disappear.** The `steel` build fails if those repositories are deleted or the commits removed.
- **Lean archives fetched by elan are not checked against a digest.** The workflow does not check them, and no such check was found in elan's two source files on downloading and installing. The rest of elan was not read.
- **Compiled Mathlib files are trusted.** They come from Mathlib's server. `leanchecker` checks the project's own modules against them, not the files themselves.
- **Time.** The build of 1 January 2027 took between 4 and 44 minutes per job. No run with `replay` is known to have been timed. Foundation has 336 Lean files. DerivedModel and SetModel have 649 together, of which Lake compiles only those needed. GitHub stops any job after 6 hours. If a job reaches its limit, it starts from nothing next time. The remedy would be to cache compiled files with the official `actions/cache`.
- **Memory.** The build of 1 January 2027 stayed within the limits. How much it used was not read. GitHub's standard Linux machine has 4 processors and 16 GB for a public repository, but 2 and 8 GB for a private one ([GitHub's table](https://docs.github.com/en/actions/reference/runners/github-hosted-runners)). The workflow allows 3 parallel Lean processes in the first case and 2 in the second. A manual run with `replay` loads all of `cardinals` in one `leanchecker` process, which may need more than there is.
- **Disk is tight.** The same table gives 14 GB. The build of 1 January 2027 fitted. Each job prints its disk use at the end.
- **Builds are long.** One push can start three jobs, the longest about three quarters of an hour.
- **The Mathlib download may fail.** The sources report that it failed for `cardinals` on their machine. `check.sh` stops in that case. In the build of 1 January 2027 it worked.

## What was not verified

- A run with the option `replay`, and whether it fits the time and memory limits.
- The printed output of the axiom audits in the build of 1 January 2027. Only the success of the jobs is recorded.

Two earlier doubts are settled. The jobs fit the limits when `replay` is off. The `cardinals` build works from start to finish in one run of `check.sh`, which the sources had not reported.

After a later build that matters, record its date in [README.md](README.md#build-state).
