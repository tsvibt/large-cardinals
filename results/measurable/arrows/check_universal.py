# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check_universal.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Small exhaustive tests for the stopping and advancing reductions."""
from itertools import product

def cut(F,j):
    return F & ((1<<j)-1)

def ge(F,T):
    return F==T or bool(F & ((T^F)&-(T^F)))

def stop(F,T,a,h):
    return F==cut(T,h)==cut(T,a)

def advance(F,T,a,h):
    R=cut(F,h)
    return ge(R,cut(T,h)) and R.bit_count()>a

def test_defaults():
    checked=0
    for n in range(6,11):
        for d in range(1,n):
            B=(1<<n)-(1<<d)
            for a in range(max(d+1,4),n):
                for h,F in product(range(a+1,n+1),range(1<<n)):
                    # A pinned default cannot stop. If support is waived
                    # on the first d positions, it must be the default trace.
                    assert not stop(F,B,a,h)
                    if advance(F,B,a,h) and not cut(F,d):
                        assert cut(F,h)==cut(B,h)
                    checked+=1
    return checked

def test_clock():
    checked=0
    for n in range(6,11):
        for a in range(4,n):
            for h,F in product(range(a+1,n+1), range(1<<n)):
                if cut(F,2)==3 or cut(F,h).bit_count()<=a: continue
                for H in range(4,h+1):
                    T=3 | (1<<(H-1))
                    # Any advance must use the fixed F. A stop is possible
                    # on this input if and only if the new threshold reaches H.
                    assert not advance(F,T,a,h)
                    assert stop(T,T,a,h)==(a>=H)
                    checked+=1
    return checked

def test_stays_quiet():
    checked=0
    for n in range(6,10):
        for F,T,H in product(range(1<<n),range(1<<n),range(5,n+1)):
            if cut(F,H).bit_count()<=4 or ge(cut(F,H),cut(T,H)): continue
            answer=cut(T,H)
            if not stop(answer,T,H-1,H): continue
            for h in range(H,n+1):
                assert not advance(F,T,4,h)
                assert stop(answer,T,h-1,h)==(cut(T,h)==answer)
                checked+=1
    return checked

if __name__=="__main__":
    print("defaults",test_defaults())
    print("clocks",test_clock())
    print("quiet",test_stays_quiet())

