import SingleMarginal

namespace GraphTailBridge
open StarGroups FiniteCoupling TwoBudget
open scoped BigOperators

/-- Under a successful frozen coloring and the alpha bound, the fair-sign tail
expectation must be at most the normalized monochromatic edge budget. -/
theorem frozen_fair_sum_bound {N k h n m : ℕ} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color)
    (hN : 0 < N) (hk : 0 < k) (hh : 0 < h) (alpha : ℝ)
    (ha : (∑ i : Fin N, ∑ j : Fin k, |bias (color ∘ store e) i j|)/(N:ℝ) ≤ alpha) :
    (∑ r : Fin k → Bool, max ((1-alpha/(k:ℝ))*totalSign r-alpha) 0)/(2:ℝ)^k ≤
      (2*((m:ℝ)-1)-(N:ℝ)*k)/(N:ℝ) := by
  let c := color ∘ store e
  let F : (Fin k → Bool) → ℝ := fun z => max (totalSign z) 0
  have htail := TailAverage.coupled_average_lower hk hN alpha (bias c)
    (fun i j => bias_abs_le_one c i j hh) ha
  have hp : (0:ℝ) < (2:ℝ)^k := by positivity
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hscaled := div_le_div_of_nonneg_right htail hp.le
  change (N:ℝ) * (∑ r : Fin k → Bool, max ((1-alpha/(k:ℝ))*totalSign r-alpha) 0)/(2:ℝ)^k ≤
    (∑ i : Fin N, ∑ r : Fin k → Bool, ∑ z, productWeight (bias c i) r z * F z)/(2:ℝ)^k at hscaled
  have hmarg : (∑ i : Fin N, ∑ r : Fin k → Bool, ∑ z, productWeight (bias c i) r z * F z)/(2:ℝ)^k =
      ∑ i : Fin N, (∑ choice : Fin k → Fin h, F (signedMatch c choice i))/(h:ℝ)^k := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    exact SingleMarginal.coupling_matches_draw c i hh F
  rw [mul_div_assoc, hmarg] at hscaled
  rw [← Finset.sum_div, Finset.sum_comm] at hscaled
  have hupper : (∑ choice : Fin k → Fin h, ∑ i : Fin N, F (signedMatch c choice i)) ≤
      (h:ℝ)^k*(2*((m:ℝ)-1)-(N:ℝ)*k) := by
    have hs (choice : Fin k → Fin h) : (∑ i : Fin N, F (signedMatch c choice i)) ≤
      2*((m:ℝ)-1)-(N:ℝ)*k := signed_single_budget e color good choice
    have he := Finset.sum_le_sum (fun choice (_ : choice ∈ Finset.univ) => hs choice)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, nsmul_eq_mul] using he
  have hhpow : (0:ℝ) < (h:ℝ)^k := pow_pos (by exact_mod_cast hh) _
  have hdiv := (div_le_div_of_nonneg_right hupper hhpow.le)
  have heq : (h:ℝ)^k*(2*((m:ℝ)-1)-(N:ℝ)*k)/(h:ℝ)^k = 2*((m:ℝ)-1)-(N:ℝ)*k := by
    field_simp
  rw [heq] at hdiv
  have hall := hscaled.trans hdiv
  apply (le_div_iff₀ hn).mpr
  rw [mul_comm]
  exact hall

end GraphTailBridge
