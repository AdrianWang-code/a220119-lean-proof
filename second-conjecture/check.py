from collections import defaultdict
from math import comb
from functools import cache
from fractions import Fraction
@cache
def C(n,k): return comb(n,k) if 0 <= k <= n else 0
@cache
def b(n,k): return C(n,k)**2*C(n+k,n)
sets=((2,),(2,3),(0,),(0,2,3,4),(0,1),(0,1,2,3,4))
def direct(n):
    p={(0,)*5:1}
    for s in sets:
        for _ in range(n):
            q=defaultdict(int,p)
            for k,v in p.items():
                for i in s:
                    if k[i]<n: q[k[:i]+(k[i]+1,)+k[i+1:]]+=v
            p=q
    return p.get((n,)*5,0)
def row_left(n,j):
    return sum(C(j,k)*C(n+k,n)**2*C(2*n-j,n-j+k) for k in range(j+1))
def row_right(n,j):
    return sum(b(n,k)*C(j+k,n) for k in range(n-j,n+1))
def hg(N,A,B,C,D,E,F):
    s=t=Fraction(1)
    for k in range(N):
        t*=Fraction((-N+k)*(A+k)*(B+k)*(C+k),(D+k)*(E+k)*(F+k)*(k+1))
        s+=t
    return s
for n in range(9):
    x=direct(n)
    y=sum(b(n,j)*row_right(n,j) for j in range(n+1))
    assert x==y
    print(n,x,flush=True)
for n in range(81):
    for j in range(n+1):
        L,R=row_left(n,j),row_right(n,j)
        assert L==R,(n,j,L,R)
        if n<=20:
            d=n-j+1; pref=C(2*n-j,n)
            assert L==pref*hg(j,n+1,-n,n+1,d,1,1)
            assert R==pref*C(n,j)**2*hg(j,n+1,2*n-j+1,-j,d,d,d)
print('direct 0..8; rows 0..80; Sears parameters 0..20: all pass')
