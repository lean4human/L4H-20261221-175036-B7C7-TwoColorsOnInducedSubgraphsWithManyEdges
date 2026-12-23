import OneBudget
import TwoBudget
import TailAverage

namespace SingleMarginal
open StarGroups FiniteCoupling TwoBudget
open scoped BigOperators

private theorem bool_sign_match {N k h : ℕ} (c : Label N k h → Bool) (i : Fin N) (j : Fin k)
    (u : Fin h) (z : Bool) :
    (c (.inl (i,j)) == c (.inr ((i,j),u))) = z ↔
      c (.inr ((i,j),u)) = (c (.inl (i,j)) == z) := by
  cases c (.inl (i,j)) <;> cases c (.inr ((i,j),u)) <;> cases z <;> decide

theorem one_coordinate {N k h : ℕ} (c : Label N k h → Bool) (i : Fin N) (j : Fin k)
    (z : Bool) (hh : 0 < h) :
    ((hits c (i,j) (c (.inl (i,j)) == z) : ℝ) / h) = (1 + sign z*bias c i j)/2 := by
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  have he : (hits c (i,j) false : ℝ) = h-(hits c (i,j) true : ℝ) := by
    have hs : (hits c (i,j) true : ℝ) + (hits c (i,j) false : ℝ) = h := by exact_mod_cast hits_sum c (i,j)
    linarith
  cases hc : c (.inl (i,j)) <;> cases z <;> simp [sign,bias,he,hc] <;> field_simp [hn] <;> ring

/-- Exact pullback of a biased sign function to independent uniform external choices. -/
theorem external_fiber_card {N k h : ℕ} (c : Label N k h → Bool) (i : Fin N) (z : Fin k → Bool) :
    ((Finset.univ : Finset (Fin k → Fin h)).filter (fun s => signedMatch c s i = z)).card =
      ∏ j, hits c (i,j) (c (.inl (i,j)) == z j) := by
  classical
  let t (j : Fin k) := (Finset.univ : Finset (Fin h)).filter
    (fun u => c (.inr ((i,j),u)) = (c (.inl (i,j)) == z j))
  have he : ((Finset.univ : Finset (Fin k → Fin h)).filter (fun s => signedMatch c s i = z)) =
      Fintype.piFinset t := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t,
      funext_iff, signedMatch, bool_sign_match]
  rw [he]
  simp only [Fintype.piFinset, Finset.card_map, Finset.card_pi]
  rfl

theorem external_average {N k h : ℕ} (c : Label N k h → Bool) (i : Fin N)
    (hh : 0 < h) (F : (Fin k → Bool) → ℝ) :
    ((∑ choice : Fin k → Fin h, F (signedMatch c choice i)) / (h:ℝ)^k) =
      ∑ z, (∏ j, (1 + sign (z j)*bias c i j)/2) * F z := by
  classical
  have hs := Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin k → Fin h)))
    (t := (Finset.univ : Finset (Fin k → Bool)))
    (g := fun choice => signedMatch c choice i) (fun _ _ => Finset.mem_univ _) F
  rw [← hs, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.sum_const, nsmul_eq_mul, external_fiber_card c i z, Nat.cast_prod]
  simp_rw [← one_coordinate c i _ _ hh]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- The expected gain computed from the coupling is the expected gain of the
actual uniform external choice. This uses a marginal distribution for each star. -/
theorem coupling_matches_draw {N k h : ℕ} (c : Label N k h → Bool) (i : Fin N)
    (hh : 0 < h) (F : (Fin k → Bool) → ℝ) :
    (∑ (r : Fin k → Bool), ∑ z, productWeight (bias c i) r z * F z) / (2:ℝ)^k =
      (∑ choice : Fin k → Fin h, F (signedMatch c choice i)) / (h:ℝ)^k := by
  rw [external_average c i hh F, Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  rw [← Finset.sum_mul]
  rw [← marginal_product (bias c i) z]
  ring

end SingleMarginal
