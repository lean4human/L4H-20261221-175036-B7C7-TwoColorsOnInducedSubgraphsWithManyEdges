import FiniteCoupling
import Mathlib.Data.Finset.Powerset

open scoped BigOperators
open FiniteCoupling
namespace FairBinomial

def support {k : ℕ} (r : Fin k → Bool) : Finset (Fin k) := Finset.univ.filter fun j => r j = true

noncomputable def equivSupport (k : ℕ) : (Fin k → Bool) ≃ Finset (Fin k) where
  toFun := support
  invFun := fun S j => decide (j ∈ S)
  left_inv r := by funext j; simp [support]
  right_inv S := by ext j; simp [support]

theorem sign_sum {k : ℕ} (r : Fin k → Bool) :
    totalSign r = 2*(support r).card - (k:ℝ) := by
  unfold totalSign support
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.mul_sum]
  have hs : (∑ j : Fin k, (1:ℝ)) = k := by simp
  rw [← hs, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases r j <;> norm_num [sign]

theorem binomial_fiber (k j : ℕ) :
    (Finset.univ.filter (fun r : Fin k → Bool => (support r).card = j)).card = k.choose j := by
  classical
  let E := equivSupport k
  apply Eq.trans (Finset.card_map E.toEmbedding).symm
  have he : (Finset.univ.filter (fun r : Fin k → Bool => (support r).card = j)).map E.toEmbedding =
      (Finset.univ : Finset (Fin k)).powersetCard j := by
    ext S
    simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_powersetCard,
      Finset.subset_univ,true_and]
    constructor
    · rintro ⟨r,hr,rfl⟩; exact hr
    · intro hs
      refine ⟨E.symm S,?_,E.apply_symm_apply S⟩
      change (E (E.symm S)).card = j
      rw [E.apply_symm_apply]; exact hs
  rw [he,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]

theorem sum_sign {k : ℕ} (f : ℝ → ℝ) :
    (∑ r : Fin k → Bool, f (totalSign r)) =
      ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * f (2*j-k) := by
  classical
  simp_rw [sign_sum]
  let g := fun j : ℕ => f (2*j-k)
  have hmaps (r : Fin k → Bool) (_ : r ∈ Finset.univ) :
      (support r).card ∈ Finset.range (k+1) := by
    have hc := Finset.card_le_univ (support r)
    simp at hc
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hc)
  have hh := Finset.sum_fiberwise_of_maps_to' hmaps g
  simp only [Finset.sum_const,nsmul_eq_mul,binomial_fiber] at hh
  exact hh.symm

end FairBinomial
