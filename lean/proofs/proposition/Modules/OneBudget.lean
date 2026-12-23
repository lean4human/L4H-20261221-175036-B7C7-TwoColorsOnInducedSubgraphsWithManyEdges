import OneRealGain
import FiniteCoupling

open scoped BigOperators
namespace StarGroups

open FiniteCoupling

def signedMatch {N k h} (c : Label N k h → Bool) (choice : Fin k → Fin h)
    (i : Fin N) (j : Fin k) : Bool :=
  c (.inl (i,j)) == c (.inr ((i,j),choice j))

theorem sign_signedMatch {N k h} (c : Label N k h → Bool) (choice : Fin k → Fin h)
    (i : Fin N) (j : Fin k) :
    sign (signedMatch c choice i j) =
      sign (c (.inl (i,j))) * sign (c (.inr ((i,j),choice j))) := by
  unfold signedMatch
  cases c (.inl (i,j)) <;> cases c (.inr ((i,j),choice j)) <;> norm_num [sign]

theorem real_extra (a b : ℕ) :
    (↑(max a b) : ℝ) = a + max ((b:ℝ)-a) 0 := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr (by exact_mod_cast h))]
    ring
  · have ht : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [max_eq_left ht, max_eq_right (sub_nonpos.mpr (by exact_mod_cast ht))]
    ring

theorem signed_single_budget {N k h n m} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (choice : Fin k → Fin h) :
    (∑ i : Fin N, max (totalSign (signedMatch (color ∘ store e) choice i)) 0) ≤
      2 * ((m:ℝ)-1) - (N:ℝ)*k := by
  let c := color ∘ store e
  let A (t : Bool) (i : Fin N) := picked c t choice i
  let C (t : Bool) (i : Fin N) := pickedSpoke c t choice i
  have hM (t : Bool) :
      (∑ i : Fin N, ((max (A t i) (2*C t i) : ℕ) : ℝ)) ≤ (m:ℝ)-1 := by
    have h := one_star_budget e color good t choice
    have hb : (∑ i : Fin N, max (A t i) (2*C t i)) + 1 ≤ m := by
      exact Nat.succ_le_of_lt h
    have hb' : ((∑ i : Fin N, max (A t i) (2*C t i) : ℕ) : ℝ) + 1 ≤ (m:ℝ) := by
      exact_mod_cast hb
    rw [Nat.cast_sum] at hb'
    linarith
  have hreal (t : Bool) :
      (∑ i : Fin N, ((A t i : ℝ) + max ((2:ℝ)*C t i - A t i) 0)) ≤ (m:ℝ)-1 := by
    have ht := hM t
    simp_rw [real_extra, Nat.cast_mul, Nat.cast_ofNat] at ht
    exact ht
  have hstar (i : Fin N) :
      max (totalSign (signedMatch c choice i)) 0 ≤
        max ((2:ℝ)*C true i-A true i) 0 + max ((2:ℝ)*C false i-A false i) 0 := by
    dsimp [C,A]
    rw [gain_identity, gain_identity]
    simp only [totalSign, sign_signedMatch]
    have h := common_color_gain (fun j => c (.inr ((i,j),choice j)))
      (fun j => c (.inl (i,j)))
    have hred :
        (∑ j : Fin k, (if c (.inl (i,j)) = true then (1:ℝ) else -1) *
          (if c (.inr ((i,j),choice j)) = true then (1:ℝ) else 0)) =
        ∑ j : Fin k, sign (c (.inl (i,j))) *
          (if c (.inr ((i,j),choice j)) then (1:ℝ) else 0) := rfl
    have hblue :
        (∑ j : Fin k, (if c (.inl (i,j)) = false then (1:ℝ) else -1) *
          (if c (.inr ((i,j),choice j)) = false then (1:ℝ) else 0)) =
        ∑ j : Fin k, -sign (c (.inl (i,j))) *
          (if c (.inr ((i,j),choice j)) then (0:ℝ) else 1) := by
      apply Finset.sum_congr rfl
      intro j _
      cases c (.inl (i,j)) <;> cases c (.inr ((i,j),choice j)) <;> norm_num [sign]
    rw [hred,hblue]
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin N) _ => hstar i
  have ht (i : Fin N) : (A true i : ℝ)+A false i = k := by
    exact_mod_cast picked_total c choice i
  have hbase : (∑ i : Fin N, ((A true i : ℝ)+A false i)) = (N:ℝ)*k := by simp [ht]
  simp only [Finset.sum_add_distrib] at hbase hsum
  have hR := hreal true
  have hB := hreal false
  simp only [Finset.sum_add_distrib] at hR hB
  change (∑ i : Fin N, max (totalSign (signedMatch c choice i)) 0) ≤ _
  linarith

end StarGroups
