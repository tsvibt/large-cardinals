# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-prefixes, commit 533829f921a5, path jobs/2026-12-30-measurable-prefixes/check_complement.py in the project's private working repository.
# Written 2026-12-30 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Local code checks for Complement.md, with no external packages."""
from itertools import product

def mask(*entries):
    return sum(1 << (t-1) for t in entries)

def dominates(S,T):
    return bool((S^T)&-(S^T)&S)

def par4(S):
    for _ in range(3):
        S &= S-1
    return (S&-S).bit_length()%2

def main():
    count=0
    for variant,d in product(range(3),range(1,5)):
        # 0 balanced, 1 fixed, 2 plus
        D=d+16
        w=D+4
        n=4*D
        ALL=(1<<n)-1
        W=(1<<w)-1
        s=d+5+(variant==2)
        b=d+4+((d+5)%2)
        B=mask(1,s) if variant else mask(1,*range(b,n+1))
        codes=[]
        for g,i,j in product(range(1,d+1),range(4),range(4)):
            h=(1,g+5,d+8+i,d+10+i+j+((d+i)%2)) if variant else (1,g+1,d+4+i,d+6+i+j+((d+i)%2))
            assert h[-1]<D*(max(i,j)+1)
            assert par4(mask(*h))==j%2
            codes.append(mask(*h,D*(max(i,j)+1)))
        if variant==2:
            codes.append(mask(1,d+6,d+7,d+8+d%2,D))
            assert par4(codes[-1])==0
        assert all(dominates(A,F) for A,F in zip(codes,codes[1:]))
        assert all(dominates(A,B) for A in codes)
        tests=[mask(1,6,7,t) if variant else mask(1,2,3,t) for t in range(w,n+1)]
        raw=[*codes,B,*tests]
        for code in raw:
            assert 2<=(code&W).bit_count()<=w-2
            dual=ALL^code
            assert dominates(B,dual)
            if variant:
                assert par4(dual)==1
            for h in range(w,n+1):
                Y=(1<<h)-1
                assert (Y&code).bit_count()<h and (Y&dual).bit_count()<h
                t=tests[h-w]
                assert dominates(t,dual)
                if code not in tests and (code!=B or not variant):
                    assert dominates(t,code)
                count+=1
    print("support and header checks",count)
if __name__=='__main__':
    main()
