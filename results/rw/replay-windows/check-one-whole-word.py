"""Small finite checks for one-whole-word.md (Replay Windows at depth d = 1).

Written by Anthropic Claude (model claude-opus-5-6), an AI system, on 2027-01-01,
under the direction of Tsvi Benson-Tilsen. Not peer reviewed. Standard library only.

A "first-bit table" is a board F(s,x,y,z) whose output word depends only on the
first bits s1,x1,y1,z1. It is given by 16 words of N bits. For such a board the
later bits of every input are irrelevant, and resuming a saved play is the same as
playing the same start again with the same first bits. So the finite contest
R(1,k,N) is decided by the direct minimax below.

What is checked:
  1. k = 1: N = 2 works, and no smaller N is allowed (N > k).
  2. k = 2: N = 3 fails for every board (there is no room for two cuts), and N = 4
     works for all 2^16 first-bit tables. Only bit 4 of an output, and the first
     bit of an output used as a start, are read at N = 4; the first bit is varied
     in two ways (copied from s1, and constant 1).
  3. k = 3: random first-bit tables at N = 6..12, and how many of them Keeper loses.
     This is a sample. It proves only the failures it finds.
  4. k = 3: one board with N = 12, found by reader b with a random walk (see
     reviews/rw-one-whole-word/review-b.md, finding 9). Keeper loses on it, and on
     each of its truncations to N = 6..11. Added 2027-01-01 after the reviews.
"""
import itertools
import random
import time


def designations(s1):
    """(side, strategy): for A the bit x1; for B the pair (y1 if x1=0, y1 if x1=1)."""
    return [("A", x) for x in (0, 1)] + [("B", g) for g in itertools.product((0, 1), repeat=2)]


def keeper_wins(F, k, N):
    """F[(s1,x1,y1,z1)] is a tuple of N bits; positions are 1..N."""

    def ok(row, label, lo, hi):
        hit = any(row[t - 1] for t in range(lo + 1, hi + 1))
        return hit if label == "A" else not hit

    def after_row(j, starts, rows, row, label, cut):
        # Keeper designates the new start, then chooses the cut of round j.
        for des in designations(row[0]):
            new_starts = starts | {(row[0], des)}
            for t in range(cut + 1, N - (k - j) + 1):
                if all(ok(r, l, cut, t) for r, l in rows):
                    if j == k or challenger(j + 1, new_starts, rows | {(row, label)}, t):
                        return True
            if j == k:
                break  # the last designation is never used
        return False

    def challenger(j, starts, rows, cut):
        for s1, (side, strat) in starts:
            for c in (0, 1):  # Challenger's first bit
                if side == "A":
                    x, y = strat, c
                    if not any(after_row(j, starts, rows, F[s1, x, y, z], "A", cut) for z in (0, 1)):
                        return False
                else:
                    x, y = c, strat[c]
                    if not all(after_row(j, starts, rows, F[s1, x, y, z], "B", cut) for z in (0, 1)):
                        return False
        return True

    return any(challenger(1, frozenset({(0, des)}), frozenset(), k) for des in designations(0))


KEYS = list(itertools.product((0, 1), repeat=4))


# Output words in the order of KEYS, that is s1 x1 y1 z1 = 0000, 0001, ..., 1111.
LOSING_BOARD_12 = """
001110010000 011101101000 111100001111 010101000000
111100101010 001000100000 010000100000 001000000011
011100100101 010101011111 011100101000 000000000000
100100010000 110010011100 000110111010 111110010000
""".split()


def main():
    t0 = time.time()
    for first in (lambda key: key[0], lambda key: 1):
        bad1 = bad2 = bad3 = 0
        for bits in itertools.product((0, 1), repeat=16):
            F = {key: (first(key), 0, 0, b) for key, b in zip(KEYS, bits)}
            bad2 += not keeper_wins(F, 2, 4)
        F = {key: (first(key), 0) for key in KEYS}
        bad1 += not keeper_wins(F, 1, 2)
        F = {key: (first(key), 0, 0) for key in KEYS}
        bad3 += not keeper_wins(F, 2, 3)
        print("k=1 N=2 losses:", bad1, "| k=2 N=3 losses:", bad3, "of 1 | k=2 N=4 losses:", bad2, "of 65536")
    rng = random.Random(1)
    for N in range(6, 13):
        losses, total = 0, 400
        for _ in range(total):
            dens = rng.choice((0.1, 0.25, 0.5))
            F = {key: tuple(int(rng.random() < dens) for _ in range(N)) for key in KEYS}
            losses += not keeper_wins(F, 3, N)
        print(f"k=3 N={N}: Keeper loses {losses} of {total} sampled first-bit tables")
    lost = []
    for N in range(6, 13):
        F = {key: tuple(int(b) for b in word[:N]) for key, word in zip(KEYS, LOSING_BOARD_12)}
        if not keeper_wins(F, 3, N):
            lost.append(N)
    print("k=3, the fixed board cut off at N: Keeper loses for N in", lost)
    print("seconds:", round(time.time() - t0, 1))


if __name__ == "__main__":
    main()
