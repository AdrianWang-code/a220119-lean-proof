# A220119, second conjecture (Chapoton, May 25 2026)
Paper proof, not formalized. Leave the first conjecture project/repository unchanged.

Write X=1+a, Y=1+c, U=Y+d, S=a+U+e. The numerator P of the Laurent polynomial is X Y U S (X+b)(S+b). The constant term of the nth power is [a^n b^n c^n d^n e^n] P^n. Put w_j=C(n,j)^2 C(n+j,n).

Extract b^n from (X+b)^n(S+b)^n: the term with j copies of b from X+b and n-j copies from S+b yields C(n,j)^2 X^(n-j) S^j. Extract e^n from S^(n+j), including the original S^n: this yields C(n+j,n)(a+U)^j. The remaining polynomial is therefore sum_j w_j X^(2n-j)Y^n U^n(a+U)^j. From its jth summand expand (a+U)^j = sum_k C(j,k) a^(j-k) U^k. Taking d^n then c^n from Y^n(Y+d)^(n+k) yields C(n+k,n)^2, and taking a^n from a^(j-k) X^(2n-j) gives C(2n-j,n-j+k). Hence the answer is sum_j w_j L(n,j), with
L(n,j)=sum_{k=0}^j C(j,k) C(n+k,n)^2 C(2n-j,n-j+k).

For each 0<=j<=n set D=n-j+1 and pref=C(2n-j,n). Using rising factorials in the defining finite series,
L = pref * 4F3[-j,n+1,-n,n+1; D,1,1;1].
R = sum_{k=0}^n w_k C(j+k,n) = pref*C(n,j)^2 * 4F3[-j,n+1,2n-j+1,-j; D,D,D;1],
since the terms k<n-j vanish and we shift k=n-j+r. These normalizations can also be checked from the constant terms and successive-term ratios.

Apply the first equality of Sears' transformation, NIST DLMF 17.9.14 https://dlmf.nist.gov/17.9.E14, with truncation index j and q-parameters a=q^(n+1), b=q^(-n), c=q^(n+1), d=q^D, e=f=q. The condition def=abc*q^(1-j) holds. As q tends to 1, each finite q-factorial (q^x;q)_k divided by (1-q)^k tends to (x)_k. Both sides are finite sums with positive ordinary lower parameters. Transformed upper parameters are -j,n+1,2n-j+1,-j and all lower parameters are D. The prefactor tends to ((-n)_j/j!)^2=C(n,j)^2. Thus L=R per j, which proves the desired CT identity for all n>=0. No conjectural recurrence or finite testing is used in the proof.

Checks: independent truncated five-variable polynomial expansion for n=0..8; binomial row equality for all 0<=j<=n<=80; exact rational series normalizations for n<=20. See check.py. An initial literature search found the standard Sears identity and the specific conjecture on https://oeis.org/A220119, but no prior exact CT derivation; do not claim priority on that basis.
