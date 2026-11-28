import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Tactic.Ring
/-!
# Chapoton's five-variable constant term for OEIS A220119

The finite sums use Vandermonde convolution and the product rule for nested
selections. The Laurent polynomial has integer coefficients and independent
integer exponents in all five variables. The public theorem `chapoton` uses
the inverse of the unit whose value is the product of the five variables.
-/

open Finset
namespace A220119Second

/-- A binomially weighted finite sum. -/
def B (m : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range (m + 1), m.choose i * f i

private theorem B_congr {m : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i, i ≤ m → f i = g i) : B m f = B m g := by
  apply sum_congr rfl
  intro i hi
  rw [h i (by simpa [Nat.lt_succ_iff] using hi)]

private theorem B_scale (m c : ℕ) (f : ℕ → ℕ) :
    B m (fun i => c * f i) = c * B m f := by
  simp only [B, mul_sum]
  apply sum_congr rfl
  intro i _
  ac_rfl

private theorem B_swap (m n : ℕ) (f : ℕ → ℕ → ℕ) :
    B m (fun i => B n (f i)) = B n (fun j => B m (fun i => f i j)) := by
  simp only [B, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  ac_rfl

/-- Vandermonde with the first index running over all selections from `a`. -/
private theorem vandDown (a b t : ℕ) (ht : a ≤ t) :
    B a (fun i => b.choose (t - i)) = (a + b).choose t := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_subset (range_mono (by omega))
  intro i _ hi
  have h : a < i := by simpa [Nat.lt_succ_iff] using hi
  simp [Nat.choose_eq_zero_of_lt h]

private theorem vandUp (a b s : ℕ) :
    B a (fun i => b.choose (s + i)) = (a + b).choose (s + a) := by
  rw [← vandDown a b (s + a) (by omega)]
  unfold B
  rw [← sum_range_reflect (fun i => a.choose i * b.choose (s + i)) (a + 1)]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ a := by simpa [Nat.lt_succ_iff] using hi
  simp only [Nat.add_sub_cancel, Nat.choose_symm hi']
  rw [show s + (a - i) = s + a - i by omega]

/-- Choose a subset and a marked subset of it, in either order. -/
private theorem B_nested (m : ℕ) (f : ℕ → ℕ → ℕ) :
    B m (fun k => B k (fun i => f i k)) =
      B m (fun i => B (m - i) (fun h => f i (i + h))) := by
  unfold B
  simp only [mul_sum]
  calc
    _ = ∑ i ∈ range (m + 1), ∑ k ∈ Ico i (m + 1),
          m.choose k * (k.choose i * f i k) := by
      apply sum_comm'
      intro k i
      simp only [mem_range, mem_Ico]
      omega
    _ = _ := by
      apply sum_congr rfl
      intro i hi
      have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
      rw [sum_Ico_eq_sum_range, show m + 1 - i = m - i + 1 by omega]
      apply sum_congr rfl
      intro h _
      rw [← mul_assoc, Nat.choose_mul (show i ≤ i + h by omega),
        show i + h - i = h by omega, mul_assoc]

private theorem B_mark (m s : ℕ) (hs : s ≤ m) (f : ℕ → ℕ) :
    B m (fun k => k.choose s * f k) = m.choose s * B (m - s) (fun h => f (s + h)) := by
  unfold B
  calc
    _ = ∑ k ∈ Ico s (m + 1), m.choose k * (k.choose s * f k) := by
      symm
      apply sum_subset
      · intro i hi
        exact mem_range.mpr (mem_Ico.mp hi).2
      · intro i hi hnot
        have hil := mem_range.mp hi
        have hlt : i < s := by
          by_contra! h
          exact hnot (mem_Ico.mpr ⟨h, hil⟩)
        simp [Nat.choose_eq_zero_of_lt hlt]
    _ = _ := by
      rw [sum_Ico_eq_sum_range, show m + 1 - s = m - s + 1 by omega, mul_sum]
      apply sum_congr rfl
      intro h _
      rw [← mul_assoc, Nat.choose_mul (show s ≤ s + h by omega),
        show s + h - s = h by omega, mul_assoc]

private theorem weighted_vand (a b t : ℕ) (ha : a ≤ t) (f : ℕ → ℕ) :
    B a (fun i => f i * (b + i).choose t) =
      B a (fun p => b.choose (t - p) * B (a - p) (fun h => f (p + h))) := by
  calc
    _ = B a (fun i => B i (fun p => b.choose (t - p) * f i)) := by
      apply B_congr
      intro i hi
      simp_rw [mul_comm _ (f i), B_scale, vandDown i b t (by omega), Nat.add_comm i b]
    _ = _ := by
      rw [B_nested]
      simp only [B_scale]

/-- The weights in the defining double sum of A220119. -/
def weight (n k : ℕ) := n.choose k ^ 2 * (n + k).choose n

def sequence (n : ℕ) :=
  ∑ j ∈ range (n + 1), weight n j * (∑ k ∈ range (n + 1), weight n k * (j + k).choose n)

def leftRow (n j : ℕ) :=
  B j (fun k => (n + k).choose n ^ 2 * (2 * n - j).choose (n - k))

def rightRow (n j : ℕ) := ∑ k ∈ range (n + 1), weight n k * (j + k).choose n

private def A (n r : ℕ) := B r (fun i => n.choose i * (n + i).choose r)

/-- Expand the square in the binomial basis in `k`. -/
private theorem square_expand (n k : ℕ) :
    (n + k).choose n ^ 2 = B k (A n) := by
  unfold A
  rw [B_nested]
  calc
    _ = B k (fun i => (n + k).choose n * n.choose i) := by
      have hv : B k n.choose = (n + k).choose n := by
        simpa only [Nat.zero_add, Nat.add_comm k n, Nat.choose_symm_add (a := k) (b := n),
          ← Nat.choose_symm_add (a := n) (b := k)] using vandUp k n 0
      rw [B_scale, hv, pow_two]
    _ = _ := by
      apply B_congr
      intro i hi
      rw [B_scale, vandUp, show k - i + (n + i) = n + k by omega, show i + (k - i) = k by omega,
        ← Nat.choose_symm_add (a := n) (b := k), mul_comm]

/-- Vandermonde rewrites the coefficient of the binomial basis from the left row. -/
private theorem A_expand (n r : ℕ) :
    A n r = B r (fun p => n.choose (r - p) * (n + r - p).choose r) := by
  unfold A
  rw [weighted_vand r n r (by omega)]
  apply B_congr
  intro p hp
  rw [vandUp, show r - p + n = n + r - p by omega, show p + (r - p) = r by omega]

private theorem left_expand (n j : ℕ) (hj : j ≤ n) :
    leftRow n j = B j (fun r => (2 * n - r).choose (n - r) * A n r) := by
  unfold leftRow
  calc
    _ = B j (fun k => B k (fun r => (2 * n - j).choose (n - k) * A n r)) := by
      apply B_congr
      intro k _
      rw [B_scale, ← square_expand, mul_comm]
    _ = _ := by
      rw [B_nested]
      apply B_congr
      intro r hr
      calc
        _ = B (j - r) (fun h => A n r * (2 * n - j).choose ((n - r) - h)) := by
          apply B_congr
          intro h _
          rw [show n - (r + h) = n - r - h by omega, mul_comm]
        _ = _ := by
          rw [B_scale, vandDown (j - r) (2 * n - j) (n - r) (by omega),
            show j - r + (2 * n - j) = 2 * n - r by omega, mul_comm]

private def H (n r : ℕ) :=
  B n (fun k => k.choose (n - r) * (n.choose k * (n + k).choose n))

private theorem right_expand (n j : ℕ) (hj : j ≤ n) :
    rightRow n j = B j (H n) := by
  calc
    _ = B n (fun k => B j (fun r => k.choose (n - r) * (n.choose k * (n + k).choose n))) := by
      unfold rightRow weight B
      apply sum_congr rfl
      intro k _
      change n.choose k ^ 2 * (n + k).choose n * (j + k).choose n =
        n.choose k * B j (fun r => k.choose (n - r) * (n.choose k * (n + k).choose n))
      simp_rw [mul_comm _ (n.choose k * (n + k).choose n), B_scale, vandDown j k n hj]
      ring
    _ = _ := B_swap _ _ _

/-- Mark n-r elements on the right, then expand the remaining binomial. -/
private theorem H_expand (n r : ℕ) (hr : r ≤ n) :
    H n r = n.choose r * B r (fun p => (2 * n - r).choose (n - p) * (n + r - p).choose (r - p)) := by
  unfold H
  rw [B_mark n (n - r) (by omega), show n - (n - r) = r by omega, Nat.choose_symm hr]
  congr 1
  calc
    _ = B r (fun h => n.choose (r - h) * (2 * n - r + h).choose n) := by
      apply B_congr
      intro h hh
      rw [Nat.choose_symm_of_eq_add (n := n) (a := n - r + h) (b := r - h) (by omega),
        show n + (n - r + h) = 2 * n - r + h by omega]
    _ = _ := by
      rw [weighted_vand r (2 * n - r) n hr]
      apply B_congr
      intro p hp
      simp_rw [show ∀ h, r - (p + h) = r - p - h by intro h; omega]
      rw [vandDown (r - p) n (r - p) (by omega), show r - p + n = n + r - p by omega]

/-- Two applications of the identity for selecting nested subsets. -/
private theorem common_term (n r p : ℕ) (hr : r ≤ n) (hp : p ≤ r) :
    (2 * n - r).choose (n - r) * n.choose (r - p) * (n + r - p).choose r =
      n.choose r * ((2 * n - r).choose (n - p) * (n + r - p).choose (r - p)) := by
  have h₁ := Nat.choose_mul (n := 2 * n - r) (k := n - p) (s := n - r) (by omega)
  have h₂ := Nat.choose_mul (n := n + r - p) (k := n - p) (s := r - p) (by omega)
  rw [show 2 * n - r - (n - r) = n by omega, show n - p - (n - r) = r - p by omega] at h₁
  rw [show n + r - p - (r - p) = n by omega, show n - p - (r - p) = n - r by omega,
    Nat.choose_symm hr] at h₂
  rw [← h₁, Nat.choose_symm_of_eq_add (n := n + r - p) (a := r) (b := n - p) (by omega),
    Nat.choose_symm_of_eq_add (n := n - p) (a := n - r) (b := r - p) (by omega)]
  calc
    _ = (2 * n - r).choose (n - p) * ((n + r - p).choose (n - p) * (n - p).choose (r - p)) := by ac_rfl
    _ = _ := by rw [h₂]; ac_rfl

/-- The finite binomial transformation for every admissible row. -/
theorem row_identity (n j : ℕ) (hj : j ≤ n) : leftRow n j = rightRow n j := by
  rw [left_expand n j hj, right_expand n j hj]
  apply B_congr
  intro r hr
  rw [A_expand, H_expand n r (by omega), ← B_scale, ← B_scale]
  apply B_congr
  intro p hp
  rw [← mul_assoc]
  exact common_term n r p (by omega) hp

noncomputable section

open LaurentPolynomial

section Univariate

variable {R : Type*} [CommSemiring R]

private theorem coeff_C_left (u : R) (p : LaurentPolynomial R) (i : ℤ) :
    (C u * p) i = u * p i :=
  AddMonoidAlgebra.single_zero_mul_apply p u i

private theorem coeff_C_right (p : LaurentPolynomial R) (u : R) (i : ℤ) :
    (p * C u) i = p i * u :=
  AddMonoidAlgebra.mul_single_zero_apply p u i

private theorem coeff_T_shift (p : LaurentPolynomial R) (u i : ℤ) :
    (p * T u : LaurentPolynomial R) i = p (i - u) := by
  simpa only [T, sub_eq_add_neg, mul_one] using
    AddMonoidAlgebra.mul_single_apply p (1 : R) u i

private theorem coeff_toLaurent (p : Polynomial R) (k : ℕ) :
    Polynomial.toLaurent p (k : ℤ) = p.coeff k := by
  exact Finsupp.mapDomain_apply Int.ofNat_injective p.toFinsupp k

private theorem coeff_linear (u : R) (m k : ℕ) :
    ((T 1 + C u) ^ m : LaurentPolynomial R) (k : ℤ) = u ^ (m - k) * (m.choose k : R) := by
  have h := coeff_toLaurent ((Polynomial.X + Polynomial.C u) ^ m) k
  simpa only [map_pow, map_add, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
    Polynomial.coeff_X_add_C_pow] using h

private theorem coeff_pair (x y : R) (n : ℕ) :
    ((T 1 + C x) ^ n * (T 1 + C y) ^ n : LaurentPolynomial R) (n : ℤ) =
      ∑ j ∈ range (n + 1), (n.choose j ^ 2) • (x ^ (n - j) * y ^ j) := by
  have h := coeff_toLaurent
    ((Polynomial.X + Polynomial.C x) ^ n * (Polynomial.X + Polynomial.C y) ^ n) n
  simp only [map_mul, map_pow, map_add, Polynomial.toLaurent_X, Polynomial.toLaurent_C,
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.coeff_X_add_C_pow] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.choose_symm hj', show n - (n - j) = j by omega]
  simp only [nsmul_eq_mul, Nat.cast_pow]
  ring

/-- Adjoin a factor with exponent -1 in the next Laurent variable. -/
def lower (u : R) : LaurentPolynomial R := C u * T (-1)

private theorem lower_pow_coeff (p : LaurentPolynomial R) (u : R) (n : ℕ) :
    (p * lower u ^ n) 0 = p (n : ℤ) * u ^ n := by
  simp only [lower, mul_pow, ← mul_assoc, T_pow, coeff_T_shift, coeff_C_right,
    ← map_pow, zero_sub, mul_neg, mul_one, neg_neg]

end Univariate

section Extractions

variable {R : Type*} [CommSemiring R]

private theorem coeff_one (m k : ℕ) :
    ((T 1 + 1 : LaurentPolynomial R) ^ m) (k : ℤ) = (m.choose k : R) := by
  simpa using coeff_linear (1 : R) m k

private theorem coeff_nat_right (p : LaurentPolynomial R) (q : ℕ) (i : ℤ) :
    (p * (q : LaurentPolynomial R)) i = p i * (q : R) := by
  simpa only [map_natCast] using coeff_C_right p (q : R) i

private theorem extract_b (x y u s : R) (n : ℕ) :
    ((C (x * y * u * s) * (T 1 + C x) * (T 1 + C s)) ^ n : LaurentPolynomial R) (n : ℤ) =
      ∑ j ∈ range (n + 1), (n.choose j ^ 2) • (x ^ (2 * n - j) * y ^ n * u ^ n * s ^ (n + j)) := by
  rw [mul_pow, mul_pow, ← map_pow, mul_assoc, coeff_C_left, coeff_pair, mul_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  simp only [nsmul_eq_mul, mul_pow, show 2 * n - j = n + (n - j) by omega, pow_add]
  ring

private theorem extract_e (x y u z : R) (n j : ℕ) :
    ((C x) ^ (2 * n - j) * (C y) ^ n * (C u) ^ n * (T 1 + C z) ^ (n + j) : LaurentPolynomial R) (n : ℤ) =
      (n + j).choose n • (x ^ (2 * n - j) * y ^ n * u ^ n * z ^ j) := by
  rw [← map_pow, ← map_pow, ← map_pow, ← map_mul, ← map_mul, coeff_C_left, coeff_linear]
  simp only [show n + j - n = j by omega, nsmul_eq_mul]
  ring

private theorem extract_d (x y a : R) (n j : ℕ) :
    ((C x) ^ (2 * n - j) * (C y) ^ n * (T 1 + C y) ^ n * (C a + (T 1 + C y)) ^ j :
      LaurentPolynomial R) (n : ℤ) =
      ∑ k ∈ range (j + 1), (j.choose k * (n + k).choose n) •
        (x ^ (2 * n - j) * a ^ (j - k) * y ^ (n + k)) := by
  rw [add_comm (C a) (T 1 + C y), add_pow (T 1 + C y) (C a) j, mul_sum, Finset.sum_apply']
  apply sum_congr rfl
  intro k _
  have h : (C x) ^ (2 * n - j) * (C y) ^ n * (T 1 + C y) ^ n *
        ((T 1 + C y) ^ k * (C a) ^ (j - k) * (j.choose k : LaurentPolynomial R)) =
      C ((j.choose k : R) * x ^ (2 * n - j) * y ^ n * a ^ (j - k)) * (T 1 + C y) ^ (n + k) := by
    simp only [map_mul, map_pow, map_natCast, pow_add]
    ring
  rw [h, coeff_C_left, coeff_linear, show n + k - n = k by omega]
  simp only [nsmul_eq_mul, Nat.cast_mul, pow_add]
  ring

end Extractions

/-- The Laurent variables, from innermost to outermost, are a, c, d, e, b. -/
abbrev L1 := LaurentPolynomial ℤ
abbrev L2 := LaurentPolynomial L1
abbrev L3 := LaurentPolynomial L2
abbrev L4 := LaurentPolynomial L3
abbrev L5 := LaurentPolynomial L4

-- Name the standard instances at each level to keep typeclass search small.
local instance : CommSemiring L1 := AddMonoidAlgebra.commSemiring
local instance : CommSemiring L2 := AddMonoidAlgebra.commSemiring
local instance : CommSemiring L3 := AddMonoidAlgebra.commSemiring
local instance : CommSemiring L4 := AddMonoidAlgebra.commSemiring
local instance : CommSemiring L5 := AddMonoidAlgebra.commSemiring

def a : L5 := C (C (C (C (T 1 : L1))))
def b : L5 := T 1
def c : L5 := C (C (C (T 1 : L2)))
def d : L5 := C (C (T 1 : L3))
def e : L5 := C (T 1 : L4)

/-- The six numerator factors in Chapoton's formula, in OEIS order. -/
def numerator : L5 :=
  (1 + c) * (1 + c + d) * (1 + a) * (1 + a + c + d + e) * (1 + a + b) * (1 + a + b + c + d + e)

/-- The Laurent monomial with exponent -1 in each of the five variables. -/
def inverseMonomial : L5 := lower (lower (lower (lower (lower (1 : ℤ)))))

def laurent : L5 := numerator * inverseMonomial

/-- Simultaneous coefficient with the same exponent in all five variables. -/
def diagonal (i : ℤ) (p : L5) : ℤ := p i i i i i

def constantTerm (p : L5) : ℤ := diagonal 0 p

private theorem clear_monomial (n : ℕ) :
    constantTerm (laurent ^ n) = diagonal (n : ℤ) (numerator ^ n) := by
  rw [laurent, mul_pow numerator inverseMonomial n]
  simp only [constantTerm, diagonal, inverseMonomial]
  rw [lower_pow_coeff, lower_pow_coeff, lower_pow_coeff, lower_pow_coeff, lower_pow_coeff,
    one_pow, mul_one]

private def xA : L1 := T 1 + 1
private def aC : L2 := C (T 1 : L1)
private def xC : L2 := C xA
private def yC : L2 := T 1 + 1
private def aD : L3 := C aC
private def xD : L3 := C xC
private def yD : L3 := C yC
private def uD : L3 := T 1 + C yC
private def sE : L4 := T 1 + C (aD + uD)

private theorem reorder_factors {R : Type*} [CommSemiring R] (a b c d e : R) :
    (1 + c) * (1 + c + d) * (1 + a) * (1 + a + c + d + e) * (1 + a + b) * (1 + a + b + c + d + e) =
      (a + 1) * (c + 1) * (d + (c + 1)) * (e + (a + (d + (c + 1)))) *
        (b + (a + 1)) * (b + (e + (a + (d + (c + 1))))) := by ac_rfl

private theorem numerator_factored :
    numerator = C (C xD * C yD * C uD * sE) *
      (T 1 + C (C xD)) * (T 1 + C sE) := by
  simp only [numerator, a, b, c, d, e, xD, yD, uD, sE, xC, yC, aD, aC, xA,
    map_add, map_mul, map_one]
  exact reorder_factors a b c d e

private def diag2 (i : ℤ) : L2 →+ ℤ :=
  (Finsupp.applyAddHom i).comp (Finsupp.applyAddHom i)

private def diag3 (i : ℤ) : L3 →+ ℤ := (diag2 i).comp (Finsupp.applyAddHom i)
private def diag4 (i : ℤ) : L4 →+ ℤ := (diag3 i).comp (Finsupp.applyAddHom i)

/-- The c and a coefficients of a fixed term of the d extraction. -/
private theorem extract_ca (n j k : ℕ) (hj : j ≤ n) (hk : k ≤ j) :
    diag2 (n : ℤ) (xC ^ (2 * n - j) * aC ^ (j - k) * yC ^ (n + k)) =
      ((n + k).choose n : ℤ) * ((2 * n - j).choose (n - k) : ℤ) := by
  change ((C xA ^ (2 * n - j) * C (T 1 : L1) ^ (j - k) * (T 1 + 1 : L2) ^ (n + k) : L2)
    (n : ℤ)) (n : ℤ) = _
  rw [← map_pow, ← map_pow, ← map_mul, coeff_C_left, coeff_one, coeff_nat_right]
  rw [T_pow, mul_one, coeff_T_shift]
  have hi : (n : ℤ) - ((j - k : ℕ) : ℤ) = ((n - (j - k) : ℕ) : ℤ) := by omega
  rw [hi]
  unfold xA
  rw [coeff_one, Nat.choose_symm_of_eq_add (n := 2 * n - j) (a := n - (j - k)) (b := n - k) (by omega),
    mul_comm]

private theorem extract_dca (n j : ℕ) (hj : j ≤ n) :
    diag3 (n : ℤ) (xD ^ (2 * n - j) * yD ^ n * uD ^ n * (aD + uD) ^ j) = (leftRow n j : ℤ) := by
  change diag2 (n : ℤ) (((C xC) ^ (2 * n - j) * (C yC) ^ n * (T 1 + C yC) ^ n *
    (C aC + (T 1 + C yC)) ^ j : L3) (n : ℤ)) = _
  rw [extract_d, map_sum]
  unfold leftRow B
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ j := by simpa [Nat.lt_succ_iff] using hk
  rw [map_nsmul, extract_ca n j k hj hk']
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Direct diagonal extraction of the five-variable numerator. -/
theorem extract_five (n : ℕ) :
    diagonal (n : ℤ) (numerator ^ n) = (∑ j ∈ range (n + 1), weight n j * leftRow n j : ℕ) := by
  change diag4 (n : ℤ) ((numerator ^ n) (n : ℤ)) = _
  rw [numerator_factored, extract_b (C xD : L4) (C yD) (C uD) sE n, map_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa [Nat.lt_succ_iff] using hj
  rw [map_nsmul]
  change _ • diag3 (n : ℤ) (((C xD) ^ (2 * n - j) * (C yD) ^ n * (C uD) ^ n *
    (T 1 + C (aD + uD)) ^ (n + j) : L4) (n : ℤ)) = _
  rw [extract_e, map_nsmul, extract_dca n j hj']
  simp only [weight, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

/-- Chapoton's five-variable constant-term identity for all natural n (OEIS A220119). -/
theorem constantTerm_eq_A220119 (n : ℕ) :
    constantTerm (laurent ^ n) = (sequence n : ℤ) := by
  rw [clear_monomial, extract_five]
  unfold sequence
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [row_identity n j (by simpa [Nat.lt_succ_iff] using hj)]
  rfl

private def raiseMonomial {R : Type*} [CommSemiring R] (u : R) : LaurentPolynomial R :=
  C u * T 1

private theorem inverse_step {R : Type*} [CommSemiring R] {u v : R} (h : u * v = 1) :
    raiseMonomial u * lower v = 1 := by
  calc
    _ = C (u * v) * (T (1 : ℤ) * T (-1)) := by
      unfold raiseMonomial lower
      rw [map_mul]
      ac_rfl
    _ = _ := by rw [← T_add, h, map_one]; simp

private theorem reorder_variables {R : Type*} [CommSemiring R] (a b c d e : R) :
    a * b * c * d * e = a * c * d * e * b := by ac_rfl

/-- The negative monomial used in `laurent` is exactly the inverse of abcde. -/
theorem denominator_mul_inverse : (a * b * c * d * e) * inverseMonomial = 1 := by
  have h : a * b * c * d * e =
      raiseMonomial (raiseMonomial (raiseMonomial (raiseMonomial (raiseMonomial (1 : ℤ))))) := by
    simp only [raiseMonomial, map_mul, map_one, one_mul]
    exact reorder_variables a b c d e
  rw [h]
  unfold inverseMonomial
  iterate 5 apply inverse_step
  exact one_mul 1

def denominatorUnit : L5ˣ := Units.mkOfMulEqOne (a * b * c * d * e) inverseMonomial denominator_mul_inverse

/-- The original formula, with division by the Laurent monomial written as a unit inverse. -/
theorem chapoton (n : ℕ) :
    constantTerm ((numerator * (↑(denominatorUnit⁻¹) : L5)) ^ n) = (sequence n : ℤ) :=
  constantTerm_eq_A220119 n

#print axioms denominator_mul_inverse
#print axioms row_identity
#print axioms extract_five
#print axioms constantTerm_eq_A220119
#print axioms chapoton

end
end A220119Second
