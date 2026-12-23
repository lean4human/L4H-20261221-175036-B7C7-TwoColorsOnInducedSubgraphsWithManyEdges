import CoupledTail

namespace TailAverage
open FiniteCoupling FairSymmetry CoupledTail
open scoped BigOperators

private theorem total_lower {k : ℕ} (r : Fin k → Bool) : -(k : ℝ) ≤ totalSign r := by
  have he : (∑ _j : Fin k, (-1 : ℝ)) = -(k : ℝ) := by simp
  rw [← he]
  exact Finset.sum_le_sum fun j _ => by cases r j <;> norm_num [sign]

/-- Sum the fixed-total comparison over the fair fibers. Both sides represent
unnormalized expectations with the same total fair-sign multiplicity. -/
theorem coupled_average_lower {k N : ℕ} (hk : 0 < k) (hN : 0 < N) (alpha : ℝ)
    (μ : Fin N → Fin k → ℝ) (hμ : ∀ i j, |μ i j| ≤ 1)
    (ha : (∑ i, ∑ j, |μ i j|)/(N : ℝ) ≤ alpha) :
    (N : ℝ) * (∑ r : Fin k → Bool, max ((1-alpha/(k:ℝ))*totalSign r-alpha) 0) ≤
      ∑ i : Fin N, ∑ r : Fin k → Bool, ∑ z,
        productWeight (μ i) r z * max (totalSign z) 0 := by
  classical
  let T := Finset.univ.image (@totalSign k)
  have hmem (r : Fin k → Bool) (_ : r ∈ Finset.univ) : totalSign r ∈ T :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let g := fun t : ℝ => max ((1-alpha/(k:ℝ))*t-alpha) 0
  have hl : (∑ t ∈ T, ((fiber k t).card : ℝ)*g t) = ∑ r : Fin k → Bool, g (totalSign r) := by
    have he := Finset.sum_fiberwise_of_maps_to' hmem g
    simpa only [fiber, Finset.sum_const, nsmul_eq_mul] using he
  let f := fun i : Fin N => fun r : Fin k → Bool =>
    ∑ z, productWeight (μ i) r z * max (totalSign z) 0
  have hr (i : Fin N) : ∑ t ∈ T, ∑ r ∈ fiber k t, f i r = ∑ r, f i r := by
    exact Finset.sum_fiberwise_of_maps_to hmem (f i)
  have step (t : ℝ) (ht : t ∈ T) :
      (N : ℝ) * ((fiber k t).card : ℝ) * g t ≤ ∑ i, ∑ r ∈ fiber k t, f i r := by
    obtain ⟨r,_ ,rfl⟩ := Finset.mem_image.mp ht
    exact fixed_total_lower hk hN alpha _ μ hμ (total_lower r) ha
  have hs := Finset.sum_le_sum step
  simp_rw [mul_assoc] at hs
  rw [← Finset.mul_sum, hl, Finset.sum_comm] at hs
  simp_rw [hr] at hs
  exact hs

end TailAverage
