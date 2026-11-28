"""Cross-check the literal double sum against the listed recurrence."""
from math import comb

def direct(n):
    b=[comb(n,j)**2*comb(n+j,j) for j in range(n+1)]
    z=[comb(v,n) for v in range(2*n+1)]
    return sum(b[j]*b[k]*z[j+k] for j in range(n+1) for k in range(n+1) if j+k>=n)

if __name__=="__main__":
    two,one=1,12
    assert direct(0)==two and direct(1)==one
    for n in range(2,101):
        num=3*(2*n-1)*(3*n*n-3*n+1)*(15*n*n-15*n+4)*one+3*(n-1)**3*(3*n-4)*(3*n-2)*two
        a,r=divmod(num,n**5)
        assert r==0 and a==direct(n) and a%((n+1)*(n+2))==0
        two,one=one,a
    print("Literal double sum agrees with recurrence n=0..100. Divisibility n=1..100.")
