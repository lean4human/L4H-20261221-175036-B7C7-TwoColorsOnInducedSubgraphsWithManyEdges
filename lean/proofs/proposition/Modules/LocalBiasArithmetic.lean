import Mathlib

namespace BiasArithmetic

theorem alpha_bound {k h N D a alpha : ℝ}
    (hk : 0 ≤ k) (hh : 0 < h) (hN : 0 < N) (_ha : 0 ≤ a) (hα : 0 ≤ alpha)
    (hD : D ≤ (1 - 1/h)*(1+k*h/N)+k/h)
    (hCS : a^2 ≤ k*D)
    (hnum : k*((h-1)*(N+k*h)+k*N) ≤ alpha^2*h*N) :
    a ≤ alpha := by
  have hmul : 0 < h*N := mul_pos hh hN
  have hbound : k*((1 - 1/h)*(1+k*h/N)+k/h) ≤ alpha^2 := by
    apply (mul_le_mul_iff_of_pos_right hmul).mp
    have hpoly :
        (k*((1 - 1/h)*(1+k*h/N)+k/h))*(h*N) =
          k*((h-1)*(N+k*h)+k*N) := by
      field_simp
    rw [hpoly, ← mul_assoc]
    exact hnum
  have hs := hCS.trans ((mul_le_mul_of_nonneg_left hD hk).trans hbound)
  by_contra! hlt
  have hpos : 0 < (a-alpha)*(a+alpha) := mul_pos (sub_pos.mpr hlt) (by linarith)
  nlinarith

end BiasArithmetic
