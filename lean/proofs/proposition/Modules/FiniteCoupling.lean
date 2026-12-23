import ProbabilityAudit

namespace FiniteCoupling
open scoped BigOperators

/-- Sign associated with a Boolean. -/
def sign (r : Bool) : ℝ := if r then 1 else -1

/-- Conditional replacement kernel: preserve the fair sign with probability
`1-|μ|`, and replace it by sign μ otherwise. -/
noncomputable def replaceWeight (μ : ℝ) (r z : Bool) : ℝ :=
  (1-|μ|) * (if z = r then 1 else 0) + |μ| * (if z = decide (0 ≤ μ) then 1 else 0)

theorem weight_nonneg (μ : ℝ) (hμ : |μ| ≤ 1) (r z : Bool) : 0 ≤ replaceWeight μ r z := by
  unfold replaceWeight
  positivity

private theorem weight_sum (μ : ℝ) (r : Bool) : ∑ z : Bool, replaceWeight μ r z = 1 := by
  cases r <;> by_cases h : 0 ≤ μ <;> simp [replaceWeight,h]

private theorem sign_mean (μ : ℝ) (r : Bool) :
    (∑ z : Bool, replaceWeight μ r z * sign z) = (1-|μ|)*sign r+μ := by
  cases r <;> by_cases h : 0 ≤ μ <;> simp [replaceWeight,sign,h,abs_of_nonneg,abs_of_neg,lt_of_not_ge]
  all_goals ring

/-- Product of the independent replacement kernels, for a fixed fair vector. -/
noncomputable def productWeight {k : ℕ} (μ : Fin k → ℝ) (r z : Fin k → Bool) : ℝ :=
  ∏ j, replaceWeight (μ j) (r j) (z j)

private theorem sum_products {k : ℕ} (F : Fin k → Bool → ℝ) :
    (∑ z : Fin k → Bool, ∏ j, F j (z j)) = ∏ j, ∑ b : Bool, F j b := by
  classical
  simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset (Finset.univ : Finset Bool) F

theorem productWeight_nonneg {k : ℕ} (μ : Fin k → ℝ) (hm : ∀ j, |μ j| ≤ 1)
    (r z : Fin k → Bool) : 0 ≤ productWeight μ r z :=
  Finset.prod_nonneg fun j _ => weight_nonneg (μ j) (hm j) _ _

theorem productWeight_sum {k : ℕ} (μ : Fin k → ℝ) (r : Fin k → Bool) :
    (∑ z, productWeight μ r z) = 1 := by
  unfold productWeight
  rw [sum_products]
  simp only [weight_sum, Finset.prod_const_one]

/-- The mean of any coordinate under the product distribution equals its
conditional replacement mean, with all other coordinate masses cancelling. -/
theorem coordinate_mean {k : ℕ} (μ : Fin k → ℝ) (r : Fin k → Bool) (j : Fin k) :
    (∑ z, productWeight μ r z * sign (z j)) = (1-|μ j|)*sign (r j)+μ j := by
  classical
  let F (i : Fin k) (b : Bool) := replaceWeight (μ i) (r i) b * (if i = j then sign b else 1)
  have he (z : Fin k → Bool) : (∏ i, F i (z i)) = productWeight μ r z * sign (z j) := by
    unfold F productWeight
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single j]
    · simp
    · intro i _ hi; simp [hi]
    · simp
  simp_rw [← he]
  rw [sum_products F, Finset.prod_eq_single j]
  · simpa [F] using sign_mean (μ j) (r j)
  · intro i _ hi
    simpa only [F, ite_eq_right hi, mul_one] using weight_sum (μ i) (r i)
  · simp

def totalSign {k : ℕ} (r : Fin k → Bool) : ℝ := ∑ j, sign (r j)

theorem conditional_sum_mean {k : ℕ} (μ : Fin k → ℝ) (r : Fin k → Bool) :
    (∑ z, productWeight μ r z * totalSign z) =
       ∑ j, ((1-|μ j|)*sign (r j)+μ j) := by
  unfold totalSign
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [coordinate_mean]

/-- Summing the replacement mass over one unnormalized fair input recovers the
Bernoulli law of bias `μ`, multiplied by two. -/
theorem marginal_coordinate (μ : ℝ) (z : Bool) :
    (∑ r : Bool, replaceWeight μ r z) = 1 + sign z * μ := by
  cases z <;> by_cases h : 0 ≤ μ <;>
    simp [replaceWeight, sign, h, abs_of_nonneg, abs_of_neg, lt_of_not_ge]
  all_goals ring

/-- Averaging the product kernel over independent fair signs recovers the product
of the independent biased sign laws. -/
theorem marginal_product {k : ℕ} (μ : Fin k → ℝ) (z : Fin k → Bool) :
    (∑ r, productWeight μ r z) / (2:ℝ)^k =
      ∏ j, (1 + sign (z j) * μ j) / 2 := by
  classical
  unfold productWeight
  rw [sum_products (fun j b => replaceWeight (μ j) b (z j))]
  simp_rw [marginal_coordinate]
  rw [Finset.prod_div_distrib]
  simp

/-- For fixed external selections, target-red and target-blue gains combine into the positive part
of the same sum of signed matched edges. -/
theorem common_color_gain {k : ℕ} (a s : Fin k → Bool) :
    max (∑ j, sign (s j) * sign (a j)) 0 ≤
       max (∑ j, sign (s j) * (if a j then 1 else 0)) 0 +
       max (∑ j, -sign (s j) * (if a j then 0 else 1)) 0 := by
  have hsum : (∑ j, sign (s j) * sign (a j)) =
       (∑ j, sign (s j) * (if a j then 1 else 0)) +
       (∑ j, -sign (s j) * (if a j then 0 else 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases a j <;> simp [sign]
  rw [hsum]
  exact ProbabilityAudit.two_color_gain _ _

end FiniteCoupling
