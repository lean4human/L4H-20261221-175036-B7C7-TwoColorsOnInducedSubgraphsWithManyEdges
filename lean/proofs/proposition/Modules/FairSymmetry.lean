import FiniteCoupling

namespace FairSymmetry

open FiniteCoupling
open scoped BigOperators

/-- The fair sign vectors of the prescribed total, with no probability normalization. -/
noncomputable def fiber (k : ℕ) (t : ℝ) : Finset (Fin k → Bool) := by
  classical
  exact Finset.univ.filter (fun r => totalSign r = t)

private noncomputable def moment (k : ℕ) (t : ℝ) (j : Fin k) : ℝ :=
  ∑ r ∈ fiber k t, sign (r j)

theorem moments_equal {k : ℕ} (t : ℝ) (i j : Fin k) : moment k t i = moment k t j := by
  classical
  let e := Equiv.swap i j
  let f := fun (r : Fin k → Bool) => r ∘ e
  have hf : Function.Bijective f := ⟨fun a b h => by
    funext u
    have hu := congrFun h (e.symm u)
    simpa [f] using hu, fun a => ⟨a ∘ e.symm, by
      funext u
      simp [f,Function.comp_def]⟩⟩
  have ht (r : Fin k → Bool) : totalSign (f r) = totalSign r := by
    unfold totalSign
    exact Equiv.sum_comp e (fun u => sign (r u))
  unfold moment fiber
  simp only [Finset.sum_filter]
  apply Fintype.sum_bijective f hf
  intro r
  simp only [ht]
  have h : e j = i := Equiv.swap_apply_right i j
  simp [f,Function.comp_def,h]

/-- Conditional on the total of fair signs, each coordinate has mean total/k.
The unnormalized identity also holds when the fiber is empty. -/
theorem conditional_coordinate_sum {k : ℕ} (t : ℝ) (j : Fin k) :
    (k : ℝ) * (∑ r ∈ fiber k t, sign (r j)) = ((fiber k t).card : ℝ)*t := by
  have hall : (∑ i : Fin k, moment k t i) = (k : ℝ) * moment k t j := by
    simp_rw [moments_equal t _ j]
    simp
  rw [show (k : ℝ) * (∑ r ∈ fiber k t, sign (r j)) = (∑ i : Fin k, moment k t i) from hall.symm]
  unfold moment
  rw [Finset.sum_comm]
  calc
    (∑ r ∈ fiber k t, ∑ i : Fin k, sign (r i)) = ∑ _r ∈ fiber k t, t := by
      apply Finset.sum_congr rfl
      intro r hr
      exact (Finset.mem_filter.mp hr).2
    _ = _ := by simp [nsmul_eq_mul]

end FairSymmetry
