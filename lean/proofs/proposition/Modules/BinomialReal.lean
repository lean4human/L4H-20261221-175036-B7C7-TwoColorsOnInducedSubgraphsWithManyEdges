import BinomialCore
import Mathlib

open scoped BigOperators
namespace BinomialCertificate

theorem factor_cast {k a j : ℕ} (ha : a ≤ k) (hk : 0 < k) :
    (summandFactor k a j : ℝ) =
      (k : ℝ) * max ((1-(a:ℝ)/k)*(2*(j:ℝ)-k)-a) 0 := by
  have hkr : (0:ℝ)<k := by exact_mod_cast hk
  have hr : (a:ℝ) ≤ k := by exact_mod_cast ha
  have h1 : (k:ℝ)*(1-(a:ℝ)/k) = k-a := by field_simp
  have h2 : (k:ℝ)*( (1-(a:ℝ)/k)*(2*(j:ℝ)-k)-a) =
      (k-a)*(2*j-k)-a*k := by
    calc
      _ = ((k:ℝ)*(1-(a:ℝ)/k))*(2*j-k)-a*k := by ring
      _ = _ := by rw [h1]
  rw [mul_max_of_nonneg _ _ hkr.le,mul_zero,h2]
  unfold summandFactor
  have cast_sub_max (x y : ℕ) : ((x-y : ℕ):ℝ) = max ((x:ℝ)-y) 0 := by
    by_cases h : y ≤ x
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    · have h' : x ≤ y := Nat.le_of_lt (Nat.lt_of_not_ge h)
      rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, max_eq_right (sub_nonpos.mpr (by exact_mod_cast h'))]
  rw [cast_sub_max, Nat.cast_mul, Nat.cast_sub ha, cast_sub_max, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_mul]
  by_cases hj : k ≤ 2*j
  · have hj' : (k:ℝ) ≤ 2*j := by exact_mod_cast hj
    rw [max_eq_left (sub_nonneg.mpr hj')]
  · have hj' : 2*(j:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_ge hj)
    have hz : (0:ℝ) ≤ (a:ℝ)*k := mul_nonneg (Nat.cast_nonneg a) (Nat.cast_nonneg k)
    have hprod : (k-a:ℝ)*(2*j-k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) (sub_nonpos.mpr hj')
    rw [max_eq_right (sub_nonpos.mpr hj'), mul_zero,
      max_eq_right (by linarith : 0 - (a:ℝ)*k ≤ 0),
      max_eq_right (by linarith : (k-a:ℝ)*(2*j-k)-a*k ≤ 0)]

end BinomialCertificate
