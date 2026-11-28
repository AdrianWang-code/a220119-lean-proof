# OEIS A220119: Two proofs and their Lean formalizations

[简体中文](README.md) · English

This repository presents proofs of two statements proposed by Frédéric Chapoton in [OEIS A220119](https://oeis.org/A220119). Both statements already have public proofs. The aim here is to provide readable derivations alongside Lean formalizations, not to claim priority.

| Statement | Written proof (Chinese) | Lean source and reproduction instructions |
| --- | --- | --- |
| **Divisibility.** For $n>0$, $(n+1)(n+2)$ divides the $n$th term of A220119. | [Proof](first-conjecture/PROOF.zh.md) | [Lean source](first-conjecture/A220119.lean) · [Reproduction instructions](first-conjecture/README.md) |
| **Constant term.** For $n\ge0$, the same double binomial sum equals the constant term of the $n$th power of a specified Laurent polynomial in five variables. | [Proof](second-conjecture/PROOF.zh.md) | [Lean source](second-conjecture/A220119Second.lean) · [Reproduction instructions](second-conjecture/README.md) |

## How do these proofs differ from earlier ones?

**Divisibility.** Both this proof and [Wentao Li's Lean proof](https://github.com/VictorLiwentao/lean-oeis-proofs/blob/v1.0.0/LeanOeisProofs/A220119.lean) handle the factor $n+1$ term by term. For $n+2$, Li uses binomial weights after a Vandermonde convolution, auxiliary sums, and Lucas congruences for small primes. Here the double sum is expressed as a coefficient in the square of a shifted polynomial. A recurrence between adjacent coefficients gives a differential congruence modulo $n+2$, and a parity argument completes the proof without cancelling $2$ modulo an even integer.

**Constant term.** Both this proof and [Lien-Hung Su's proof](https://doi.org/10.5281/zenodo.23980342) (Theorem 10.1, pp. 25–26) start by taking coefficients successively. Su reduces the resulting finite sum to Whipple's terminating balanced hypergeometric transformation. The Lean proof here expands both sides in a common binomial basis and matches the terms using finite Vandermonde convolutions and an identity for nested binomial coefficients. The written proof also records an earlier approach using Sears's transformation, which is not formalized here. The [OEIS entry source](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A220/A220119.seq) cites both prior proofs.

We hope these derivations give readers ideas for similar divisibility problems and constant-term identities, and help people learning Lean follow the formalization alongside the written proof.
