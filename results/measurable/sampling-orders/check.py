# Provenance. Imported 2026-12-31. Source: branch cardinals/measurable-candidates, commit c681631d7f77, path jobs/2026-12-26-measurable-candidates/check.py in the project's private working repository.
# Written 2026-12-26 by OpenAI Codex (GPT model; the source does not name the version).
# Status: draft.
# Changes at import: none.
# Not peer reviewed.
from itertools import permutations,product
from math import prod,factorial
def ends(w):
 n=len(w)
 return tuple(next((j for j in range(i+1,n) if w[i]<w[j]),n) for i in range(n))
def arcs(p):
 a=[]; seen=[]
 for i in p:
  j=min((x for x in seen if x>i),default=len(p))
  if j<len(p):a.append((i,j))
  seen.append(i)
 return tuple(sorted(a))
def ok(w,a):
 return all(w[i]<w[j] for i,j in a)
def hook(w):
 return prod(j-i for i,j in enumerate(ends(w)))
def check(n,h):
 pp=[(p,arcs(p)) for p in permutations(range(n))]
 for w in product(range(h),repeat=n):
  r=ends(w)
  k=0
  for p,a in pp:
   pi={x:i for i,x in enumerate(p)}
   b=all(pi[i]<pi[j] for i in range(n) for j in range(i+1,r[i]))
   assert ok(w,a)==b
   k+=int(b)
  assert k*hook(w)==factorial(n)

def cover(n,h):
 e=set(ends(w) for w in product(range(h),repeat=n))
 return sum(not any(x!=y and all(a<=b for a,b in zip(x,y)) for x in e) for y in e)

def total(n,h):
 return sum(factorial(n)//hook(w) for w in product(range(h),repeat=n))

def chains(n,h):
 from math import comb
 t=[1]*(n+2)
 for _ in range(h-1):
  s=[1]
  for m in range(1,n+2):
   s.append(sum(comb(m-1,a)*t[a+1]*s[m-1-a] for a in range(m)))
  t=s
 return t[n+1]

def costs(n,h):
 p=[factorial(m) for m in range(n+1)]
 for _ in range(h-1):
  s=[1]
  for m in range(1,n+1):
   s.append(min((m-a)*p[a]*s[m-a-1] for a in range(m)))
  p=s
 return p

if __name__=='__main__':
 for n in range(1,7):
  check(n,3)
 for h in range(1,5):
  print("levels",h)
  for n in range(1,8):
   assert total(n,h)==chains(n,h)
   assert min(hook(w) for w in product(range(h),repeat=n))==costs(n,h)[n]
  print("covers", [cover(n,h) for n in range(1,9)])
  print("minimum products",costs(12,h)[1:])
 print("checks passed")
