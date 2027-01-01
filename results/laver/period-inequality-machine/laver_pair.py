#!/usr/bin/env python3
# Provenance. Imported 2026-12-31. Source: branch cardinals/busy-beaver-pi01, commit 548f066538cc, path jobs/2026-12-27-busy-beaver-pi01/laver_pair.py in the project's private working repository.
# Written 2026-12-27 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
"""Binary blank-tape machine for the comparison of Laver rows 1 and 2.

Run with Python 3.10+ and no arguments for the literal transition table.
Use --test for bounded checks. H is external. The alphabet is 0, 1.
No claim of independence is made. See laver_pair.md for the paper argument.

The question is Dmitriy Volynkin's, https://mathoverflow.net/q/519793
The arithmetic recurrence, moving mark and stack push adapt the evaluator
in https://github.com/hzyhhzy/laver-table-results/blob/main/busy-beaver/q5-27/proof.md
The two-row search, frame management and return convention are different.
"""
from functools import lru_cache
import sys

T = {}
def row(state, zero, one):
    assert state not in T
    T[state] = (zero, one)

def scan(state, direction, on_blank):
    row(state, on_blank, '1'+direction+state)

def fixed(state, transition):
    # A total table even on unreachable inputs.
    row(state, transition, transition)

# Store P, Q as runs separated by one zero. Initially P=2, Q=P+2.
fixed('start', '1Rs2')
fixed('s2', '1Lcopy1')

# Duplicate a unary block leftward past k separators. The first 0 beyond
# the rightmost source bit is the exit cell. The entire source is restored.
for k, end in ((1,'wide'), (3,'which')):
    copy = 'copy'+str(k)
    row(copy, '0R'+end, '0L'+copy+'L'+str(k))
    for j in range(k,0,-1):
        scan(copy+'L'+str(j),'L','0L'+copy+'L'+str(j-1))
    scan(copy+'L0','L','1R'+copy+'R'+str(k))
    for j in range(k,0,-1):
        scan(copy+'R'+str(j),'R','0R'+copy+'R'+str(j-1))
    scan(copy+'R0','R','1R'+copy)

# A trailing singleton means fuse the twins to form 2P+2, then copy
# again. Without it, append two bits to the right twin to make Q.
row('wide','1LaddQ','0Lfuse')
fixed('addQ','1LbackQ')
fixed('fuse','1Ljoin')
scan('join','L','1LbackP1')
scan('backP1','L','0Rcopy1')

# From P 0 Q, copy Q and then P, both across three zeros. In the
# second copy the intervening block is the new q, not the stored P.
scan('backQ','L','0Rcopy3')
row('which','0LturnQ','1LturnP')
fixed('turnQ','0LoverQ')
scan('overQ','L','0LbackP3')
scan('backP3','L','0Rcopy3')
fixed('turnP','0LoverP')
scan('overP','L','0Lgap')
fixed('gap','0Loverq')
scan('overq','L','0Loverp')
scan('overp','L','0Rrun')

# Evaluate a left fold, with a double zero before the saved (P,Q).
# On a positive active block, the next cell after its separator
# distinguishes a right operand from the end of the stack.
row('run','0Rpop','1Ractive')
scan('active','R','0Roperand')
row('pop','0RzeroEven','0Rrun')
row('operand','0Lpositive','1Lguard')
fixed('guard','1Rfirst')
fixed('first','1Rcount1')
fixed('count1','1Rcount')

# Mark one of d=q-1 counted positions. The mark walks left by one,
# jumping to the newest position when it encounters the left guard.
row('count','0Ltest','1Lseek')
row('seek','0Lseek','0Lshift')
row('shift','1Rback','1Rreset')
row('back','0Rback','0Rcount')
row('reset','0Rreset','1Rcount')
row('test','0Lrestore','1LeraseZeros')

# A final mark means d is a power of two. Leave that mark as a
# return address. Erase everything to its left and resume with 0.
row('eraseZeros','0LeraseZeros','0LeraseOnes')
row('eraseOnes','0Rreturn','0LeraseOnes')
row('return','0Rreturn','0Rrun')

# Otherwise restore q, remove the guard, and use two moving separators
# to replace p 0 q by p 0 (q+1) 0 p without moving the stack tail.
row('restore','1Lrestore','1Lleftward')
row('leftward','1Lleftward','1Lcut')
fixed('cut','0Lseed')
scan('seed','L','0Lappend')
scan('append','L','1Rcross')
scan('cross','R','0Rmove')
scan('move','R','1Ltake')
row('take','1Lrecede','0Rsend')
scan('send','R','1Lsplit')
fixed('split','0Lmiddle')
scan('middle','L','0Lseed')
# The seeded left copy has one extra bit. Repartition the blocks and
# restart from the beginning of the active block.
fixed('recede','0Loverp')

# Clear a positive root result, then use parity of the saved P to
# distinguish a trial of row 2 (even) from a trial of row 1 (odd).
fixed('positive','0Lclear')
row('clear','0Rlocate','0Lclear')
row('locate','0Rlocate','1RposOdd')
row('posOdd','0RH','1RposEven')
row('posEven','0Rdec','1RposOdd')
row('zeroEven','0Lgrow','1RzeroOdd')
row('zeroOdd','0Lshrink','1RzeroEven')
scan('grow','L','1RtoQ')
scan('shrink','L','0Rremove')
fixed('remove','0RtoDec')
scan('toQ','R','0Rcopy3')
scan('toDec','R','0Rdec')

# Decrement Q. A remaining singleton is the marker for width doubling.
scan('dec','R','0Ldrop')
fixed('drop','0Llast')
fixed('last','1Lmany')
row('many','0LbackP1','1LbackQ')

# Reuse states on disjoint reads. For each (u,v) the unmerged run only
# reaches u on 0 and v on 1. backP3 and backQ have the same scan behavior.
PAIRS = [('start','last'), ('s2','drop'), ('addQ','remove'),
         ('fuse','recede'), ('turnQ','split'), ('turnP','cut'),
         ('gap','first'), ('guard','count1')]
NEED = {s:b for pair in PAIRS for b,s in enumerate(pair)}
RENAME = {v:u for u,v in PAIRS}
RENAME['backP3']='backQ'

def rename(s):
    return RENAME.get(s,s)

def combine():
    machine = {}
    for s, r in T.items():
        dest = machine.setdefault(rename(s),[None,None])
        for b,t in enumerate(r):
            if s in NEED and NEED[s]!=b:
                continue
            edge = t[:2]+rename(t[2:])
            assert dest[b] in (None,edge)
            dest[b]=edge
    assert all(all(r) for r in machine.values())
    return machine

M = combine()

def table():
    number = {s:i for i,s in enumerate(M,1)}
    number['H'] = 0
    def encode(t):
        return t[:2]+str(number[t[2:]])
    print('# state  read0  read1  name   (start 1, halt 0)')
    for s, (a,b) in M.items():
        print(f'{number[s]:3}  {encode(a):>5}  {encode(b):>5}  {s}')

def blocks(*sizes):
    return '0'.join('1'*s for s in sizes)

def simulate(state, initial, stop, limit=2_000_000, head=0):
    ones = {i for i,b in enumerate(initial) if b=='1'}
    for tick in range(1,limit+1):
        bit=int(head in ones)
        t = T[state][bit]
        assert state not in NEED or NEED[state]==bit, (state, bit)
        assert M[rename(state)][bit] == t[:2]+rename(t[2:])
        (ones.add if t[0]=='1' else ones.discard)(head)
        head += 1 if t[1]=='R' else -1
        state = t[2:]
        if state=='H' or state in stop:
            lo, hi = min(ones,default=0), max(ones,default=-1)
            tape=''.join('1' if i in ones else '0' for i in range(lo,hi+1))
            return state, tape, head-lo, tick
    raise RuntimeError((state, tick))

def forward(w):
    # Independent positive-representative construction.
    a = [[w]*(w+1) for _ in range(w+1)]
    a[w][1:] = range(1,w+1)
    for i in range(w-1,0,-1):
        for j in range(1,w+1):
            a[i][j] = a[a[i][j-1]][i+1]
    return a

def column(q):
    d = q-1
    return (1 << (d-1).bit_length()) - d

@lru_cache(None)
def z(p,q):
    if not p:
        return q-1
    assert q >= 2
    return 0 if column(q)==0 else z(z(p,q+1),p)

def check():
    assert __debug__, 'run without -O'
    assert all(t[0] in '01' and t[1] in 'LR' and (t[2:] in T or t[2:]=='H')
               for r in T.values() for t in r)
    print(len(M), 'working states,', sum(t[2:]=='H' for r in M.values() for t in r), 'halt edges')
    n=0
    for w in (4,8,16,32,64,128,256):
        a=forward(w)
        for p in range(1,w):
            for q in range(2,w+2):
                assert z(p,q)==w-a[w-p][column(q)]
                n+=1
    print(n,'arithmetic comparisons')
    # The complete evaluator and exit code, with a saved frame unrelated
    # to the active operands. Check both answers and the single halt edge.
    paths=set()
    n=0
    a=forward(16)
    for p in range(1,16):
        for q in range(2,18):
            for P in (6,7):
                result=a[16-p][column(q)]!=16
                paths.add((P%2,result))
                s,t,h,_=simulate('run',blocks(p,q)+'00'+blocks(P,5),{'copy3','backP1'})
                target='H' if P%2 and result else 'copy3'
                assert s==target,(p,q,P,result,s,t,h)
                if s!='H':
                    expected = (P+1,5) if P%2==0 and not result else (P-P%2,4)
                    assert (t,h)==(blocks(*expected),expected[0]+1),(p,q,P,s,t,h)
                n+=1
    print(n,'physical evaluations, exit cases',sorted(paths))
    # Bypass the costly products for broad checks of the outer controller.
    n=0
    for w in (4,8,16,32,64):
        for Q in range(w,1,-1):
            for P in (w-2,w-1):
                f=blocks(P,Q)
                s,t,h,_=simulate('copy3',f,{'run'},head=P+1)
                assert (s,t,h)==('run',f+'00'+f,0),(P,Q,s,t,h)
                for positive in (False,True):
                    trial=('111' if positive else '')+'00'+f
                    s,t,h,_=simulate('run',trial,{'copy3'})
                    if P%2 and positive:
                        assert s=='H'
                    else:
                        if P%2==0 and not positive:
                            target=(P+1,Q)
                        elif Q>2:
                            target=(w-2,Q-1)
                        else:
                            target=(2*w-2,2*w)
                        assert (s,t,h)==('copy3',blocks(*target),target[0]+1),(P,Q,positive,s,t,h)
                    n+=1
    print(n,'controller cases')
    s,t,h,tick=simulate('start','',{'run'})
    steps=tick
    for w in (4,8,16):
        a=forward(w)
        for Q in range(w,1,-1):
            for i in (2,1):
                f=blocks(w-i,Q)
                assert (s,t,h)==('run',f+'00'+f,0),(w,i,Q,s,t,h)
                s,t,h,tick=simulate('run',t,{'copy3'})
                steps+=tick
                assert s=='copy3'
                s,t,h,tick=simulate(s,t,{'run'},head=h)
                steps+=tick
                if a[i][column(Q)]!=w:
                    break
        print('blank tape reached width',2*w,'at step',steps)
        f=blocks(2*w-2,2*w)
        assert (s,t,h)==('run',f+'00'+f,0)
    # Replay the final table on its own from blank, with no test hooks.
    ones=set()
    head=0
    state='start'
    for _ in range(steps):
        t=M[state][head in ones]
        (ones.add if t[0]=='1' else ones.discard)(head)
        head += 1 if t[1]=='R' else -1
        state=t[2:]
    assert state=='run' and {x-head for x in ones}=={i for i,c in enumerate(f+'00'+f) if c=='1'}
    print('all checks passed')

if __name__=='__main__':
    if sys.argv[1:]==['--test']:
        check()
    elif len(sys.argv)==1:
        table()
    else:
        raise SystemExit('usage: python3 laver_pair.py [--test]')
