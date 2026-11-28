import A220119Second

open Finset A220119Second

namespace A220119Audit

-- Check the denominator and the simultaneous coefficient in the public API.
example : (A220119Second.denominatorUnit : L5) = a * b * c * d * e := rfl
example (p : L5) : constantTerm p = p 0 0 0 0 0 := rfl

/-- The full five-variable expression and the original OEIS double sum. -/
theorem original_formula (n : ℕ) :
    let P : L5 :=
      (1 + c) * (1 + c + d) * (1 + a) * (1 + a + c + d + e) *
        (1 + a + b) * (1 + a + b + c + d + e) * (↑(denominatorUnit⁻¹) : L5)
    (P ^ n) 0 0 0 0 0 =
      ((∑ j ∈ range (n + 1), ∑ k ∈ range (n + 1),
        n.choose j ^ 2 * n.choose k ^ 2 * (n + j).choose n *
          (n + k).choose n * (j + k).choose n : ℕ) : ℤ) := by
  calc
    _ = (A220119Second.sequence n : ℤ) := chapoton n
    _ = _ := by
      unfold A220119Second.sequence weight
      congr 1
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      ac_rfl

#print axioms original_formula

end A220119Audit
