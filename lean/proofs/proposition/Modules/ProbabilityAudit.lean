import Mathlib

namespace ProbabilityAudit

open scoped BigOperators

/-- Positive-part Jensen over a finite probability space. -/
theorem positive_part_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    max (∑ i ∈ s, w i * x i) 0 ≤ ∑ i ∈ s, w i * max (x i) 0 := by
  apply max_le
  · exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) (hw i hi))
  · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hw i hi) (le_max_right _ _))

/-- The gain terms in the two colors dominate half the coupled sign gain. -/
theorem two_color_gain (r b : ℝ) : max (r + b) 0 ≤ max r 0 + max b 0 := by
  apply max_le
  · exact add_le_add (le_max_left _ _) (le_max_left _ _)
  · exact add_nonneg (le_max_right _ _) (le_max_right _ _)

/-- The normalized expected number of incident edges in the two-draw test. -/
theorem two_draw_expectation (h p : ℝ) (hh : 1 < h) :
    ((h*p)*(h*p-1)+(h*(1-p))*(h*(1-p)-1))/(h*(h-1)) =
      (1+(2*p-1)^2)/2 - (1-(2*p-1)^2)/(2*(h-1)) := by
  have hn : h ≠ 0 := by linarith
  have hd : h-1 ≠ 0 := by linarith
  field_simp [hn,hd]
  ring

/-- Bound the mean after replacements by the same affine lower bound in every star. -/
theorem coupled_lower_bound (k a alpha total mean : ℝ) (hk : 0 < k) (hT : -k ≤ total)
    (ha : a ≤ alpha) (hm : -a ≤ mean) :
    max ((1-alpha/k)*total-alpha) 0 ≤ max ((1-a/k)*total+mean) 0 := by
  apply max_le_max_right
  have h : 0 ≤ (alpha-a)*(1+total/k) := mul_nonneg (by linarith) (by
    have ht : (-1 : ℝ) ≤ total/k := (le_div_iff₀ hk).mpr (by simpa using hT)
    linarith)
  have h' : (1-a/k)*total+mean - ((1-alpha/k)*total-alpha) =
      (alpha-a)*(1+total/k) + (mean+a) := by ring
  linarith

/-- The conditioning-by-symmetry and independent replacement identities enter
as the two scalar moments. The result allows any signed sum of the biases. -/
theorem coupled_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (k a alpha total mean : ℝ) (hk : 0 < k)
    (hT : -k ≤ total) (ha : a ≤ alpha) (hm : -a ≤ mean)
    (hmean : (∑ i ∈ s, w i * x i) = (1-a/k)*total+mean) :
    max ((1-alpha/k)*total-alpha) 0 ≤ ∑ i ∈ s, w i * max (x i) 0 := by
  refine (coupled_lower_bound k a alpha total mean hk hT ha hm).trans ?_
  rw [← hmean]
  exact positive_part_jensen s w x hw

end ProbabilityAudit
