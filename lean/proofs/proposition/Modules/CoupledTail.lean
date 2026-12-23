import FairSymmetry

namespace CoupledTail

open FiniteCoupling FairSymmetry
open scoped BigOperators

/-- The normalized coordinate moment, written as an unnormalized sum. -/
private theorem coordinate_sum_div {k : ℕ} (hk : 0 < k) (t : ℝ) (j : Fin k) :
    (∑ r ∈ fiber k t, sign (r j)) = ((fiber k t).card : ℝ)*(t/k) := by
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have he := conditional_coordinate_sum t j
  field_simp [hne]
  linear_combination he

/-- Fixed-total fair sign configurations yield the precise conditional total after replacement. -/
theorem conditional_star_sum {k : ℕ} (hk : 0 < k) (t : ℝ) (μ : Fin k → ℝ) :
    (∑ r ∈ fiber k t, ∑ z, productWeight μ r z * totalSign z) =
      ((fiber k t).card : ℝ)*((1-(∑ j, |μ j|)/k)*t+(∑ j,μ j)) := by
  simp_rw [conditional_sum_mean]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, coordinate_sum_div hk t]
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hf : (∑ x : Fin k, (1-|μ x|) * (↑(fiber k t).card * (t/↑k))) =
      (∑ x : Fin k, (1-|μ x|)) * (↑(fiber k t).card * (t/↑k)) := by rw [Finset.sum_mul]
  rw [hf, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hne : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  field_simp [hne]

/-- Jensen after averaging over equally weighted stars, the fair sign fiber, and independent
replacements. This is the lower bound for a fixed fair total used in the counterexample. -/
theorem fixed_total_lower {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (alpha t : ℝ)
    (μ : Fin N → Fin k → ℝ) (hμ : ∀ i j, |μ i j| ≤ 1) (ht : -(k : ℝ) ≤ t)
    (ha : (∑ i, ∑ j, |μ i j|)/(N : ℝ) ≤ alpha) :
    (N : ℝ) * ((fiber k t).card : ℝ) * max ((1-alpha/(k:ℝ))*t-alpha) 0 ≤
      ∑ i : Fin N, ∑ r ∈ fiber k t, ∑ z, productWeight (μ i) r z * max (totalSign z) 0 := by
  classical
  let a := (∑ i, ∑ j, |μ i j|)/(N : ℝ)
  let b := (∑ i, ∑ j, μ i j)/(N : ℝ)
  let M : ℝ := (N : ℝ) * ((fiber k t).card : ℝ)
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hb : -a ≤ b := by
    unfold a b
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ hN'.le
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => neg_abs_le _))
  have hval (s : ℝ) : max (M*s) 0 = M*max s 0 := by
    have hM : 0 ≤ M := by positivity
    rcases le_total 0 s with h | h
    · rw [max_eq_left h, max_eq_left (mul_nonneg hM h)]
    · rw [max_eq_right h, max_eq_right (mul_nonpos_of_nonneg_of_nonpos hM h), mul_zero]
  have hmean : (∑ i : Fin N, ∑ r ∈ fiber k t, ∑ z, productWeight (μ i) r z * totalSign z) =
      M*((1-a/k)*t+b) := by
    simp_rw [conditional_star_sum hk]
    unfold M a b
    rw [← Finset.mul_sum]
    simp_rw [sub_mul]
    repeat rw [Finset.sum_add_distrib]
    repeat rw [Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_mul, ← Finset.sum_div]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul,one_mul]
    have hn : (N : ℝ) ≠ 0 := ne_of_gt hN'
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    field_simp [hn,hk']
  calc
    _ ≤ M * max ((1-a/(k:ℝ))*t+b) 0 :=
      mul_le_mul_of_nonneg_left (ProbabilityAudit.coupled_lower_bound _ _ _ _ _ (by exact_mod_cast hk) ht ha hb)
        (by positivity)
    _ = max (∑ i : Fin N, ∑ r ∈ fiber k t, ∑ z, productWeight (μ i) r z * totalSign z) 0 := by
      rw [hmean, hval]
    _ ≤ _ := by
      apply max_le
      · exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) (productWeight_nonneg _ (hμ i) r z)
      · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun z _ =>
          mul_nonneg (productWeight_nonneg _ (hμ i) r z) (le_max_right _ _)

end CoupledTail
