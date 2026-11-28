#include <cstdio>
#include <gmpxx.h>
#include <cassert>
#include <cstdlib>
int main(int argc,char**argv) {
  int max_n = argc==2 ? atoi(argv[1]):20000;
  mpz_class a=1,b=12,c,t,u,z,m;
  for(int n=2;n<=max_n;n++){
    mpz_class x=n;
    t=3*(2*x-1)*(3*x*x-3*x+1)*(15*x*x-15*x+4);
    u=3*(x-1)*(x-1)*(x-1)*(3*x-4)*(3*x-2); z=x*x*x*x*x;
    c=t*b+u*a;
    if(!mpz_divisible_p(c.get_mpz_t(),z.get_mpz_t())) return 2;
    mpz_divexact(c.get_mpz_t(),c.get_mpz_t(),z.get_mpz_t());
    m=(x+1)*(x+2);
    if(!mpz_divisible_p(c.get_mpz_t(),m.get_mpz_t())){
       fprintf(stderr,"counterexample n=%d\n",n);return 1;
    }
    a.swap(b); b.swap(c);
  }
  printf("Exact recurrence, all n=1..%d passed; n=0 excluded.\n",max_n);
}
