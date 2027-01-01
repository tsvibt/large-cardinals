> **Provenance.** Imported 2026-12-31. Source: branch cardinals/lean-rw-binary-20261230-results, commit c8560b2b198d, path jobs/2026-12-27-replay-windows/feedback-boundary.md in the project's private working repository. Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version). Status: draft. Changes at import: file renamed. Not peer reviewed.

# How many different games can a row open?

27 December 2026 · Consequences of the one-game proof · Draft

**Result.** A fixed bound on the number of different successor games gives a ZFC theorem, however large the bound is in the round count and tail length. A bound of $\lfloor\log_2 N\rfloor$ on the number of different games on the **entire** board still permits a finite simulation of arbitrary table registration. The same holds for any fixed number of iterated logarithms. The latter observation is a diagnostic for the project exclusion, not a proposal to optimize the universal decoder.

This file uses the [original rule](replay-windows.md#1-the-finite-question), the [numerical formulation $Q$](numerical-finitization.md) and the [one-game proof](one-game-investigation.md). The historical notes remain unchanged.

## 1. Count games, not rows

Each start $s$ has a section $G_s=F(s,-)$, viewed as a causal table on the play tracks $x,y,z_1,\ldots,z_d$. Two starts are equivalent here when their sections are equal as **functions**, including on plays not yet made. They can keep different designations and histories. The immediate successor sections of a section $G$ are
$$
 \operatorname{Next}(G)=\{G_{G(u)}: u=(x,y,z_1,\ldots,z_d)\}.
$$
For reachability start at $G_{0^N}$, using all inputs and all finite iterations of this operation. Use $0^\omega$ in the infinite version. This notion safely overestimates what a given strategy can reach.

**ZFC theorem.** For every $d,k,b$, with $k,b\ge1$, some $N>k$ suffices for all boards with $|\operatorname{Next}(G)|\le b$ at each reachable section. This includes arbitrary replay and unrestricted reuse of starts. The restriction is decidable on a finite board. The number of different output words can still be $2^N$.

For instance, output the bitwise exclusive-or of $y$ and the constant word with bit $s_1$. Every word can occur at the seed on raw inputs. All starts beginning with the same bit give the same game, so $b=2$ suffices to cover the possible successor sections. This illustrates the scope of the restriction, independently of how easily that particular example is solved.

### The simultaneous countable lemma

Fix an externally countable family of infinite tables $G_i$ (one fixed arity will do). There exists one real $r$ such that **all** of them have a side and a winning bit policy for the projected recurrence condition with all quantifiers restricted to $C=\mathcal A(r)$, the sets arithmetical in $r$. Each table code and each chosen policy belongs to $C$.

Run the auxiliary Borel game of [§2 of the one-game proof](one-game-investigation.md#2-a-single-strategy-with-a-common-countable-range-for-the-quantifiers) separately for each table. Take winning auxiliary strategies $\sigma_i$. Now let $r$ code the entire list of tables and auxiliary strategies. In game $i$ fix the opponent's spare track to $r$, and simulate $\sigma_i$. Against any ordinary opponent stream in $C$, the combined play $w$ is arithmetical in $r$ and computes $r$. Thus $\mathcal A(w)=C$. This is exactly the individual argument, and the **same** $r$ works for every $i$. The family is fixed externally before $r$ is chosen. We never require $C$ to contain a listing of its own members.

### Applying the lemma

The finite restriction on successors survives taking prefixes. Any finite chain of compatible sections can be lifted to a longer board by extending its plays and using their actual outputs, one step at a time. Distinct shorter sections stay distinct. If all lengths admitted losing boards in the restricted class, the finitely branching tree of their prefixes would yield an infinite losing board. On it, $b+1$ different immediate successors of a reachable section would be distinguished by finitely many labels at some common finite truncation, which is impossible.

Its reachable family is therefore countable. Include the full board code as well in the join $r$ above. Each time a new start appears in a history over $C$, its section is in that family. Use the corresponding policy. No uniform choice function inside $C$ is necessary, since any actual history uses only finitely many policies. The selection of bad Challenger moves is arithmetical in the history and the full board, exactly as in §3 of the one-game proof. Keep the appropriate tail polarity at every saved prefix. At each inspection go beyond all quiet flashes including on the newly born row, and beyond a new hit on each older live row. This contradicts a bad terminal position as before.

The same proof works for any class closed under truncation for which every limit board has **countably many reachable sections**. It also works with a list of $b$ arbitrary games supplied before the first move, where Challenger can register a member afresh in each round. For the latter claim take a branch through losing lists of length $b$ and use the countable lemma for that list. A finite list bound may be chosen as an arbitrary function of $d,k$ before the horizon is found.

### A finite consequence for strategy-dependent restrictions

Suppose for each reachable $G$, each fixed bit policy for A sees at most $a$ different successor sections on compatible plays, and each fixed bit policy for B sees at most $b$. In both counts allow all whole words. Then $|\operatorname{Next}(G)|\le ab$.

Take one representative play per distinct successor. Colour a pair of representatives by the side making the first different public bit, breaking ties of entire public plays in favour of A. Any set of pairs all coloured A, in the sense of a homogeneous set of representatives, is compatible with one B policy. At any common B history the prescribed B bit must agree. Likewise a B-homogeneous set is compatible with one A policy. The largest such set sizes are thus at most $b$ and $a$, respectively.

The product of the two largest homogeneous sizes is at least the number of representatives. At a leaf with identical public plays the two sizes are the population and one. At a node where A moves, the A-size is the sum for its nonempty children, the B-size is the maximum. These operations interchange where B moves. Induction gives the product bound. In particular, bounding the available successors separately along every policy of **both** sides also gives a ZFC theorem. A condition solely on the selected winning policy is a different restriction.

## 2. A very slowly growing cap can still admit arbitrary registrations

Let $E(t)=2^t$, and for a fixed nonnegative integer $q$ put
$$
 b_q(N)=\max(1,\lfloor\log_2^{\circ q}N\rfloor).
$$
For small arguments take each logarithm as at least 1. Equivalently use the integer floor logarithm clamped at 1 in each iteration. Write $R^{(q)}$ for original RW restricted to at most $b_q(N)$ different sections globally. Use $R^{(q)}_d$ for the fixed-depth version.

**Draft finite comparison.** For each fixed $q$, over PA these assertions are equivalent to the corresponding unrestricted RW assertions, both at each fixed $d$ and for the diagonal sentence. This is an equivalence of size-existence questions, not an identification at a fixed size.

The easy direction is restriction. For the converse simulate the fresh-table contest $Q$ of the same word length, which suffices by [audit §2](replay-windows-audit.md#2-a-finite-test-of-what-the-feedback-rule-buys). The proof uses the following three types of sections. Set $b=b_q(N)$ and $m=\lfloor\log_2(b-2)\rfloor$. We take the number of physical rounds $K$ so large that $N>K$ implies $b\ge4$.

1. As in the audit output $y_1$ at time 1 everywhere. When $s_2=0$, output ones at even positions and $y_t$ at odd positions. This is the seed section. It forces side A and can issue any start with all even bits 1.
2. For $s_2=s_1=1$ use **one** comparison game for all scales. Let B ask a question $0^c1$ followed by $c$ bits for $i$, starting at $y_1$. From time 2 until a response is due output 1, also if the question never finishes. At and after $p=2c+2$ output $[x_p=[i\le t]]$. The whole-word tail is ignored.
3. For $s_2=1,s_1=0$ use the slot section of the audit with payload bits $s_{2j+1}$ **only for $j\le m$**. To recall the addressing, remove the first 1 from the numeral of $j$ in base two. If the remaining bits match $n\ge1$ complete columns of all $D+2$ play tracks, emit the payload bit at time $2j+1$. Output zero elsewhere from time 2 on. Bits whose physical address does not fit are never read.

These rules are causal and give at most $2+2^m\le b$ different sections, regardless of the number of starts. Issue the comparison game once via the seed in the first physical round. The designation for it must be A. Otherwise play dummy A bits and then try the two possible response bits against B's question. If it never finishes the output has ones from time 2. If it finishes the rows have ones before the response and complementary values thereafter. Two quiet rows cannot survive a common subsequent inspection.

At a cut $T\ge16$ with at least four rounds still available, use this same comparison game with
$$
 c=\lfloor(T-2)/2\rfloor,\qquad f(T)=2^c-1.
$$
The response is written by time $T$. On canonical questions of this length a zero at index 0 loses immediately at the first later test. A first zero at index $i>0$ lets the two inputs $i-1,i$ force both disjoint inspections three and four to contain $i-1$, as in [the finite jump lemma](numerical-finitization.md#3-four-rounds-force-a-jump). Hence all responses are 1. Asking $i=2^c-1$ advances the cut to at least $f(T)$ within two rounds. Since $f(T)\ge2T+6$ at $T\ge16$ (check 16 and 17 and step by two), $f(f(T))\ge E(T)$. Four rounds thus force one exponential jump, keeping two extra rounds in reserve at the end.

For a target of $k$ rounds take $K$ large enough that
$$
 K\ge\max\{16,E^{\circ q}(4),3+k(2+4(q+3))\}.
$$
At fixed depth take also $K\ge d$ and $D=d$. On the diagonal take $D=K$ and ignore the extra tracks of the simulation. A winning prescription for the restricted board must exist at the resulting $N$ by hypothesis.

In each target round issue the new table by the seed, play or replay on any previously issued or new table, and take the physical cut $T$ after these two rounds as the virtual cut. Write the requested table into **all** the available matching slots up to $m$ when issuing it. Then use $4(q+3)$ physical rounds to force $q+3$ exponential jumps. The reserved two rounds justify the last comparison. We obtain
$$
 N\ge E^{\circ(q+3)}(T),\qquad
 b\ge E^{\circ3}(T),\qquad
 m\ge E^{\circ2}(T)-1\ge 2^{(D+2)T+2}-1.
$$
The last inequality uses $D\le T$ and $T\ge16$. Consequently all slots through length $T$ fit both the payload cap and the physical horizon. They have already been passed by the end of the jumps. There was no need to know $T$ when the table was issued.

For each older live row the first physical inspection of the new block has a hit after all the slots through the preceding virtual cut. Its matching length belongs to the new virtual interval. For an older quiet row every matching slot for the new virtual interval occurs after the preceding virtual cut and by the end of the current jumps, a stretch covered by quiet tests. Thus no hit is possible there. All replays retain the same occurrence and the same preceding words. The initial round and reserved final rounds contribute no virtual moves. All calculations are finite and uniform in $k,d$ for fixed $q$.

**Decision.** Record both bounds as diagnostics and redirect. A bounded supply of successor games before the horizon is chosen is too weak. A numerical cap rising with the horizon, even one as small as any fixed iterated logarithm here, can leave full programmability intact. The results do not classify all growing caps. They also do not show that the unrestricted scheme is independent without its separate lower argument. An intrinsic successor operation would need a restriction on *which* sections can arise, beyond these counts.

