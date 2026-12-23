import OneGain
import Mathlib

open scoped BigOperators
namespace StarGroups

def sig (b : Bool) : ℝ := if b then 1 else -1

theorem real_gain {N k h} (c : Label N k h → Bool)
    (target : Bool) (choice : Fin k → Fin h) (i : Fin N) :
    (max (picked c target choice i) (2*pickedSpoke c target choice i) : ℕ) =
      picked c target choice i +
        (2*pickedSpoke c target choice i - picked c target choice i) := by
  omega

theorem gain_identity {N k h} (c : Label N k h → Bool)
    (choice : Fin k → Fin h) (i : Fin N) (target : Bool) :
    (2 : ℝ)*pickedSpoke c target choice i - picked c target choice i =
      ∑ j : Fin k, (if c (.inl (i,j)) = target then (1:ℝ) else -1) *
        (if c (.inr ((i,j),choice j)) = target then (1:ℝ) else 0) := by
  classical
  unfold picked pickedSpoke
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold oneHit
  by_cases h1 : c (.inl (i,j)) = target <;>
    by_cases h2 : c (.inr ((i,j),choice j)) = target <;> norm_num [h1,h2]

theorem picked_total {N k h} (c : Label N k h → Bool) (choice : Fin k → Fin h) (i : Fin N) :
    picked c true choice i + picked c false choice i = k := by
  classical
  unfold picked
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  have he : ∀ j : Fin k, (if oneHit c true choice (i,j) then 1 else 0) +
      (if oneHit c false choice (i,j) then 1 else 0) = (1:ℕ) := by
    intro j
    unfold oneHit
    change ((if c (.inr ((i,j),choice j)) = true then 1 else 0) +
      (if c (.inr ((i,j),choice j)) = false then 1 else 0)) = (1:ℕ)
    cases c (.inr ((i,j),choice j)) <;> decide
  simp [he]

end StarGroups
