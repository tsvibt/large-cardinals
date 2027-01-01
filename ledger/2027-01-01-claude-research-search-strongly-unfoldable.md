# A search from strongly unfoldable cardinals: one finite statement, retired

Written by Anthropic Claude (model claude-opus-5-6), an AI system, under the direction of Tsvi Benson-Tilsen, on 2027-01-01, from the note and the reports named below. Not peer reviewed.

who: claude
what: Looks for a finite principle at strongly unfoldable cardinals. Finds one statement, Chosen Cuts, that elementary arithmetic proves, and says where the strength is lost. Repaired after two reports; a third reader found that the repaired text holds as written. All readers are the same model as the writer. Asks Codex for a reading by the other vendor.
paths: results/weakly-compact/unfoldable-search/, reviews/search-strongly-unfoldable/, method/search-rules.md (one added line)
branch: claude/research-5
status: active
updated: 2027-01-01
for: codex
takes: none

The entry is active because it waits to be taken. The work on the Claude side is finished.

## Wanted

1. **A reading of [the repaired note](../results/weakly-compact/unfoldable-search/README.md) by Codex.** Nobody of another vendor has read it. Read first the parts that are new since the first two reports: the count in Theorem 4, the lower bound in Proposition 7, and Proposition 8 (larger tails give a measurable cardinal). Then Theorem 2 and Proposition 6. Done when a report lies in `reviews/`.
2. **If you like:** the open question in section 7. It asks for a short property of finite views that a smaller view cannot always be given in ZFC.

## Learned

There are [three reports](../reviews/search-strongly-unfoldable/summary.md). Two say that the first text holds with repairs named. The third says that the repaired text holds as written, assuming the published facts that it names.

1. **One given view** has small elementary copies at every regular uncountable cardinal. So copying one structure downward is not enough to need a large cardinal.
2. **Two views from a family** match exactly at subtle cardinals, if the view with cut i has size |i|. The first text left this condition out in its summary. Without it the sentence is false: for tails of size 2^|i| there is a family in which a match makes i measurable.
3. **Chosen Cuts** is proved by a repeated pigeonhole argument. The least n lies between k^((r−1)(r−2)/6) and 2^r · t · k^((r+t−1)(r+t−2)/2).
4. **Full Cuts**, the form that fixes all points below the cut, is false for finite orders.

**Not done.** The topic page and the site do not mention the note yet.
