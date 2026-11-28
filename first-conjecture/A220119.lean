import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The exact natural-number sequence A220119 and its first conjectured factor.
The proof is term-by-term, for all natural n (including n = 0).
-/

namespace A220119

def weight (n j : ℕ) : ℕ :=
  (n.choose j)^2 * (n + j).choose n

def seq (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    weight n j * weight n k * (j + k).choose n

/-- The adjacent-binomial identity provides an explicit multiple of n+1. -/
private theorem dvd_index_weight (n j : ℕ) : n + 1 ∣ j * weight n j := by
  have h : n + 1 ∣ j * (n + j).choose n := by
    refine ⟨(n + j).choose (n + 1), ?_⟩
    have h' := (Nat.choose_succ_right_eq (n + j) n).symm
    rw [show n + j - n = j by omega] at h'
    simpa only [Nat.mul_comm] using h'
  rw [show j * weight n j = (n.choose j)^2 * (j * (n+j).choose n) by
    unfold weight; ac_rfl]
  exact Nat.dvd_mul_left_of_dvd h _

/-- Stronger than the first factor of the conjecture: every summand is a multiple. -/
theorem first_factor_summand (n j k : ℕ) :
    n + 1 ∣ weight n j * weight n k * (j + k).choose n := by
  let x := weight n j
  let y := weight n k
  let z := (j + k).choose n
  change n + 1 ∣ x * y * z
  have hj : n + 1 ∣ j * x := dvd_index_weight n j
  have hk : n + 1 ∣ k * y := dvd_index_weight n k
  have hz : n + 1 ∣ (j + k + 1) * z := by
    refine ⟨(j + k + 1).choose (n + 1), ?_⟩
    dsimp [z]
    rw [Nat.add_one_mul_choose_eq]
    ac_rfl
  have h : n + 1 ∣ (j + k) * (x * y * z) := by
    rw [Nat.add_mul]
    apply Nat.dvd_add
    · rw [show j * (x * y * z) = (j*x) * (y*z) by ac_rfl]
      exact Nat.dvd_mul_right_of_dvd hj _
    · rw [show k * (x * y * z) = (k*y) * (x*z) by ac_rfl]
      exact Nat.dvd_mul_right_of_dvd hk _
  have h' : n + 1 ∣ (j + k + 1) * (x * y * z) := by
    rw [show (j+k+1)*(x*y*z) = (x*y)*((j+k+1)*z) by ac_rfl]
    exact Nat.dvd_mul_left_of_dvd hz _
  rw [Nat.add_mul, Nat.one_mul] at h'
  exact (Nat.dvd_add_right h).mp h'

theorem first_factor (n : ℕ) : n + 1 ∣ seq n := by
  unfold seq
  apply Finset.dvd_sum
  intro j _
  apply Finset.dvd_sum
  intro k _
  exact first_factor_summand n j k

end A220119

/-!
Integer arithmetic identities for the binomial weight.  They are true on all
indices (the standard Nat.choose is zero above n), including boundary j=n.
-/

namespace A220119

/-- The natural-number cubic recurrence. The right side uses truncated subtraction. -/
theorem weight_recur_nat (n j : ℕ) :
    (j+1)^3 * weight n (j+1) =
    (n-j)^2 * (n+j+1) * weight n j := by
  have hb : (n+j+1).choose n * (j+1) = (n+j).choose n * (n+j+1) := by
    simpa only [show n+j+1-n = j+1 by omega] using (Nat.choose_mul_succ_eq (n+j) n).symm
  unfold weight
  rw [show n + (j+1) = n+j+1 by omega]
  calc
    _ = (n.choose (j+1) * (j+1))^2 * ((n+j+1).choose n * (j+1)) := by ring
    _ = _ := by rw [Nat.choose_succ_right_eq n j, hb]; ring

/-- Integer version of the recurrence, with genuine signed subtraction. -/
theorem weight_recur (n j : ℕ) :
    ((j:ℤ)+1)^3 * (weight n (j+1):ℤ) =
    ((n:ℤ)-(j:ℤ))^2 * ((n:ℤ)+(j:ℤ)+1) * (weight n j:ℤ) := by
  by_cases h : j ≤ n
  · have hr := congrArg (fun a : ℕ => (a:ℤ)) (weight_recur_nat n j)
    push_cast [Nat.cast_sub h] at hr
    exact hr
  · have h1 : n < j := by omega
    have h2 : n < j+1 := by omega
    simp [weight, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

/-- Falling two indices on the binomial coefficient exposes n+2. -/
theorem weight_index2 (n j : ℕ) :
    ((n:ℤ)+2) ∣ (j:ℤ)*((j:ℤ)-1)*(weight n j:ℤ) := by
  cases j with
  | zero => simp
  | succ r =>
    let j := r+1
    change ((n:ℤ)+2) ∣ (j:ℤ)*((j:ℤ)-1)*(weight n j:ℤ)
    have h1 : (n+j).choose n * j = (n+j).choose (n+1)*(n+1) := by
      simpa only [Nat.add_sub_cancel_left] using (Nat.choose_succ_right_eq (n+j) n).symm
    have h2 : (n+j).choose (n+1) * (j-1) = (n+j).choose (n+2)*(n+2) := by
      simpa only [show n+j-(n+1)=j-1 by omega] using
        (Nat.choose_succ_right_eq (n+j) (n+1)).symm
    have hn : n+2 ∣ j*(j-1)*weight n j := by
      refine ⟨(n.choose j)^2 * (n+1) * (n+j).choose (n+2), ?_⟩
      unfold weight
      calc
        _ = ((n+j).choose n * j) * (j-1) * (n.choose j)^2 := by ring
        _ = ((n+j).choose (n+1)*(j-1)) * (n+1) * (n.choose j)^2 := by rw [h1]; ring
        _ = _ := by rw [h2]; ring
    have hj : 1 ≤ j := by dsimp [j]; omega
    obtain ⟨w,hw⟩ := hn
    refine ⟨(w:ℤ), ?_⟩
    have hs := congrArg (fun a : ℕ => (a:ℤ)) hw
    push_cast [Nat.cast_sub hj] at hs
    exact hs

/-- All nonconstant weights are even. -/
theorem weight_even (n j : ℕ) (hj : 0 < j) : (2:ℤ) ∣ (weight n j:ℤ) := by
  have hC : 2 ∣ (2*j).choose j := Nat.two_dvd_centralBinom_of_one_le hj
  have hm : (n+j).choose (2*j) * (2*j).choose j =
      (n+j).choose n * n.choose j := by
    have hh := Nat.choose_mul (n:=n+j) (k:=2*j) (s:=j) (by omega)
    rw [show n+j-j = n by omega, show 2*j-j=j by omega] at hh
    rw [← Nat.choose_symm_add (a:=n) (b:=j)] at hh
    exact hh
  have he : 2 ∣ weight n j := by
    obtain ⟨w,hw⟩ := hC
    refine ⟨n.choose j * (n+j).choose (2*j) * w, ?_⟩
    unfold weight
    calc
      _ = n.choose j * ((n+j).choose n * n.choose j) := by ring
      _ = _ := by rw [← hm, hw]; ring
  exact_mod_cast he

end A220119

/-!
The differential-to-coefficient implication in the A220119 proof.
All formal polynomial computations take place in ℤ[X]; in particular,
the extra factor of 2 obtained before division in the last step is not lost.
-/

namespace A220119

open Polynomial

private theorem coeff_div_of_deriv {m : ℤ} {P : ℤ[X]}
    (h : C m ∣ P.derivative) (r : ℕ) : m ∣ (r : ℤ) * P.coeff r := by
  cases r with
  | zero => simp
  | succ r =>
    have hr := (C_dvd_iff_dvd_coeff _ _).mp h r
    simpa only [coeff_derivative, Nat.cast_succ, Nat.succ_eq_add_one, mul_comm] using hr

private theorem shift_div {m c z : ℤ} (h : m ∣ (m - c) * z) : m ∣ c * z := by
  obtain ⟨r, hr⟩ := h
  refine ⟨z - r, ?_⟩
  linear_combination -hr

/-- The cancellation by 2 is made only after lifting the derivative to twice the modulus. -/
private theorem twice_cancel {m u : ℤ} (hu : 2 * m ∣ (m - 2) * u) (hev : 2 ∣ u) : m ∣ u := by
  obtain ⟨r, hr⟩ := hu
  obtain ⟨s, hs⟩ := hev
  refine ⟨s - r, ?_⟩
  have he : 2 * u = 2 * (m * (s - r)) := by linear_combination m * hs - hr
  linarith only [he]

private theorem v_coeff {m : ℤ} {V W : ℤ[X]} (r : ℕ) (hm : (r : ℤ) = m - 3)
    (hV : C m ∣ V.derivative) (hW : C m ∣ W.derivative)
    (hVW : C m ∣ 4 * V - 3 * W) : m ∣ V.coeff r := by
  have hv := coeff_div_of_deriv hV r
  have hw := coeff_div_of_deriv hW r
  rw [hm] at hv hw
  obtain ⟨a, ha⟩ := shift_div hv
  obtain ⟨b, hb⟩ := shift_div hw
  obtain ⟨c, hc⟩ := (C_dvd_iff_dvd_coeff _ _).mp hVW r
  simp only [coeff_sub, coeff_ofNat_mul] at hc
  refine ⟨c + b - a, ?_⟩
  linear_combination hc + hb - ha

private theorem w_coeff {m : ℤ} {V W : ℤ[X]} (r : ℕ) (hm : (r : ℤ) = m - 4)
    (hV : C m ∣ V.derivative) (hW : C m ∣ W.derivative)
    (hVW : C m ∣ 4 * V - 3 * W) : m ∣ W.coeff r := by
  have hv := coeff_div_of_deriv hV r
  have hw := coeff_div_of_deriv hW r
  rw [hm] at hv hw
  obtain ⟨a, ha⟩ := shift_div hv
  obtain ⟨b, hb⟩ := shift_div hw
  obtain ⟨c, hc⟩ := (C_dvd_iff_dvd_coeff _ _).mp hVW r
  simp only [coeff_sub, coeff_ofNat_mul] at hc
  refine ⟨b - a + c, ?_⟩
  linear_combination hb - ha + hc

/-- The polynomial coefficient argument, in a form independent of binomial coefficients. -/
theorem poly_finish (n : ℕ) (hn : 0 < n) (G : ℤ[X])
    (hdd : C ((n : ℤ) + 2) ∣ G.derivative.derivative)
    (hode : C ((n : ℤ) + 2) ∣ 4 * G - (3 + 4 * X) * G.derivative)
    (heven : C (2 : ℤ) ∣ G - 1) : (n : ℤ) + 2 ∣ (G^2).coeff n := by
  let m : ℤ := (n : ℤ) + 2
  let L := G.derivative
  let K := G - X * L
  let V := K * L
  let W := L^2
  have hL : C m ∣ L.derivative := hdd
  have hK : C m ∣ K.derivative := by
    obtain ⟨p,hp⟩ := hL
    use -X * p
    change (G - X * L).derivative = _
    simp only [derivative_sub, derivative_mul, derivative_X, one_mul, hp]
    change L - (L + X * (C m * p)) = _
    ring
  have hV : C m ∣ V.derivative := by
    obtain ⟨p,hp⟩ := hK
    obtain ⟨q,hq⟩ := hL
    use p * L + K * q
    change (K * L).derivative = _
    rw [derivative_mul, hp, hq]
    ring
  have hW : C m ∣ W.derivative := by
    obtain ⟨q,hq⟩ := hL
    use C 2 * L * q
    change (L^2).derivative = _
    rw [derivative_sq, hq]
    ring
  have hVW : C m ∣ 4 * V - 3 * W := by
    obtain ⟨p,hp⟩ := hode
    use p * L
    change 4 * ((G - X * L) * L) - 3 * (L^2) = C m * (p * L)
    change 4 * G - (3 + 4 * X) * L = C m * p at hp
    linear_combination L * hp
  have hxv : m ∣ (X * V).coeff n := by
    cases n with
    | zero => simp
    | succ r =>
      rw [coeff_X_mul]
      exact v_coeff r (by dsimp [m]; ring) hV hW hVW
  have hxw : m ∣ (X^2 * W).coeff n := by
    cases n with
    | zero => simp [pow_two, mul_assoc]
    | succ s =>
      cases s with
      | zero => simp [pow_two, mul_assoc]
      | succ r =>
        rw [coeff_X_pow_mul W 2 r]
        exact w_coeff r (by dsimp [m]; ring) hV hW hVW
  have hU : C (2 * m) ∣ (K^2).derivative := by
    obtain ⟨p,hp⟩ := hK
    use K * p
    rw [derivative_sq, hp, C_mul]
    ring
  have heK : C (2 : ℤ) ∣ K - 1 := by
    obtain ⟨p,hp⟩ := heven
    have hg : G = 1 + C (2 : ℤ) * p := by linear_combination hp
    use p - X * p.derivative
    change G - X * G.derivative - 1 = _
    rw [hg, derivative_add, derivative_one, derivative_C_mul, zero_add]
    ring
  have heU : C (2 : ℤ) ∣ K^2 - 1 := by
    obtain ⟨p,hp⟩ := heK
    use p * (K + 1)
    linear_combination (K + 1) * hp
  have heu : (2 : ℤ) ∣ (K^2).coeff n := by
    have h := (C_dvd_iff_dvd_coeff _ _).mp heU n
    simpa [coeff_sub, coeff_one, hn.ne'] using h
  have hu : m ∣ (K^2).coeff n := by
    apply twice_cancel _ heu
    simpa [m] using coeff_div_of_deriv hU n
  have hsq : G^2 = K^2 + X * V + X * V + X^2 * W := by
    dsimp only [K,V,W]; ring
  rw [hsq, coeff_add, coeff_add, coeff_add]
  exact dvd_add (dvd_add (dvd_add hu hxv) hxv) hxw

private theorem comp_const_div {d : ℤ} {P : ℤ[X]} (h : C d ∣ P) (Q : ℤ[X]) :
    C d ∣ P.comp Q := by
  obtain ⟨p,hp⟩ := h
  use p.comp Q
  rw [hp, C_mul_comp]

/-- Translation by one takes the coefficient recurrence's differential equation to
the coordinate in which we extract the target coefficient. -/
theorem translated_finish (n : ℕ) (hn : 0 < n) (F : ℤ[X])
    (hdd : C ((n : ℤ) + 2) ∣ F.derivative.derivative)
    (hode : C ((n : ℤ) + 2) ∣ F.derivative - 4 * (X * F.derivative - F))
    (heven : C (2 : ℤ) ∣ F - 1) : (n : ℤ) + 2 ∣ ((F.comp (X + 1))^2).coeff n := by
  apply poly_finish n hn
  · simpa only [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero,
      one_mul] using comp_const_div hdd (X + 1)
  · have h := comp_const_div hode (X + 1)
    simp only [sub_comp, mul_comp, ofNat_comp, X_comp] at h
    simp only [derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul]
    convert h using 1; ring
  · simpa only [sub_comp, one_comp] using comp_const_div heven (X + 1)

end A220119

open Polynomial

namespace A220119

noncomputable def F (n : ℕ) : ℤ[X] :=
  ∑ j ∈ Finset.range (n + 1), monomial j (weight n j : ℤ)

lemma coeff_F (n i : ℕ) : (F n).coeff i = (weight n i : ℤ) := by
  classical
  rw [F, finset_sum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  split_ifs with hi
  · rfl
  · simp [weight, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi)]

lemma bridge (n : ℕ) :
    (((F n).comp (X + 1)) ^ 2).coeff n = (seq n : ℤ) := by
  classical
  simp only [F, sum_comp, monomial_comp, pow_two, Finset.sum_mul,
    Finset.mul_sum, finset_sum_coeff, seq, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [show C (weight n k : ℤ) * (X + 1) ^ k * (C (weight n j : ℤ) * (X + 1) ^ j) =
      C ((weight n j : ℤ) * (weight n k : ℤ)) * (X + 1) ^ (j + k) by
    rw [pow_add, Polynomial.C_mul]; ac_rfl]
  rw [coeff_C_mul, coeff_X_add_one_pow]

lemma weight_ode (n j : ℕ) :
    (n + 2 : ℤ) ∣ (j + 1 : ℤ) * (weight n (j + 1) : ℤ) -
      4 * ((j : ℤ) - 1) * (weight n j : ℤ) := by
  obtain ⟨a, ha⟩ := weight_index2 n j
  have hs := weight_index2 n (j + 1)
  push_cast at hs
  obtain ⟨b, hb⟩ := hs
  have hr := weight_recur n j
  refine ⟨(j + 4 : ℤ) * a - (j + 2 : ℤ) * b +
    (((n : ℤ) - j)^2 + ((n : ℤ) - 2*j - 2)*((j : ℤ)-1)) * (weight n j : ℤ), ?_⟩
  linear_combination hr + (j + 4 : ℤ) * ha - (j + 2 : ℤ) * hb

lemma F_double (n : ℕ) : C (n + 2 : ℤ) ∣ (F n).derivative.derivative := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h := weight_index2 n (i + 2)
  push_cast at h
  simp only [coeff_derivative, coeff_F, Nat.cast_add, Nat.cast_one]
  convert h using 1
  ring

lemma F_ode (n : ℕ) :
    C (n + 2 : ℤ) ∣ (F n).derivative - 4 * (X * (F n).derivative - F n) := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h := weight_ode n i
  rw [show (4 : ℤ[X]) = C (4 : ℤ) by norm_num]
  cases i with
  | zero =>
    simp only [coeff_sub, coeff_derivative, coeff_X_mul_zero, coeff_C_mul, coeff_F, zero_sub] at *
    convert h using 1
    push_cast
    ring
  | succ i =>
    simp only [coeff_sub, coeff_derivative, coeff_X_mul, coeff_C_mul, coeff_F] at *
    convert h using 1
    push_cast
    ring

lemma F_even (n : ℕ) : C (2 : ℤ) ∣ F n - 1 := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  cases i with
  | zero => simp [coeff_sub, coeff_F, weight]
  | succ i =>
    simpa [coeff_sub, coeff_F, coeff_one] using weight_even n (i + 1) (by omega)

theorem conjecture (n : ℕ) (hn : 0 < n) : (n + 1) * (n + 2) ∣ seq n := by
  have hz := translated_finish n hn (F n) (F_double n) (F_ode n) (F_even n)
  rw [bridge] at hz
  have ht : n + 2 ∣ seq n := by exact_mod_cast hz
  have hc : (n + 1).Coprime (n + 2) := by
    change (n + 1).Coprime ((n + 1) + 1)
    simp
  exact hc.mul_dvd_of_dvd_of_dvd (first_factor n) ht

#print axioms conjecture

end A220119
