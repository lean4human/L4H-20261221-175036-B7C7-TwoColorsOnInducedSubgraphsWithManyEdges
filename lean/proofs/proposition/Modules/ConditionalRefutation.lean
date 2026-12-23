import GraphTailBridge
import LocalBiasArithmetic

namespace ConditionalRefutation
open StarGroups TwoBudget FiniteCoupling
open scoped BigOperators

/-- Numerical conditions which suffice to contradict the frozen edge-coloring proposition. -/
theorem no_color_of_tail {N k h n m : ℕ} (e : Vertex N k h ≃ Fin n)
    (hN : 0 < N) (hk : 0 < k) (hh : 1 < h) (hm : 0 < m)
    (hsize : n=N*(k+1)+k*h) (hmn : n=2*m-1)
    (alpha : ℝ) (ha : 0 ≤ alpha)
    (hnum : (k:ℝ)*(((h:ℝ)-1)*((N:ℝ)+(k:ℝ)*h)+(k:ℝ)*N) ≤ alpha^2*(h:ℝ)*N)
    (htail : (1+(k:ℝ)*h/(N:ℝ))*(2:ℝ)^k <
      ∑ r : Fin k → Bool, max ((1-alpha/(k:ℝ))*totalSign r-alpha) 0) :
    ¬ ∃ color : Fin n × Fin n → Bool, GoodFrozen (edgeSet e) m color := by
  rintro ⟨color,hgood⟩
  let c := color ∘ store e
  have hs : (2:ℝ)*((m:ℝ)-1) ≤ (N:ℝ)*((k:ℝ)+1)+(k:ℝ)*h := by
    have hhsize : 2*m-1 = N*(k+1)+k*h := hmn.symm.trans hsize
    have hpre : 2*(m-1) ≤ N*(k+1)+k*h := by omega
    have hcast : ((2*(m-1) : ℕ) : ℝ) ≤ ((N*(k+1)+k*h : ℕ) : ℝ) := by exact_mod_cast hpre
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one,
      Nat.cast_ofNat] using hcast
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hfrac : 2*((m-1:ℕ):ℝ)/(N:ℝ) - (k:ℝ) ≤ 1+(k:ℝ)*h/(N:ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have hp : 0 < (N:ℝ) := hn
    apply (mul_le_mul_iff_of_pos_right hp).mp
    field_simp [hn.ne']
    nlinarith only [hs]
  have hf : 0 ≤ 1-1/(h:ℝ) := by
    have hs : (1:ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
    have hi : (1:ℝ)/(h:ℝ) ≤ 1 := (div_le_iff₀ hh').mpr (by simpa using hs)
    linarith
  have hD0 := mean_square_bound e c (m-1) hN hh (hasCap_of_good e color hgood)
  have hD : (∑ i : Fin N, ∑ j : Fin k, (bias c i j)^2)/(N:ℝ) ≤
      (1+(k:ℝ)*h/(N:ℝ))*(1-1/(h:ℝ))+k/(h:ℝ) :=
    hD0.trans (add_le_add_left (mul_le_mul_of_nonneg_right hfrac hf) _)
  have hAbs : (∑ i : Fin N, ∑ j : Fin k, |bias c i j|)/(N:ℝ) ≤ alpha :=
    BiasArithmetic.alpha_bound (by positivity) hh' hn (by positivity) ha
      (by rwa [mul_comm (1-1/(h:ℝ))]) (mean_abs_sq_le c hN) hnum
  have hB := GraphTailBridge.frozen_fair_sum_bound e color hgood hN hk (by omega) alpha hAbs
  have hb : (2*((m:ℝ)-1)-(N:ℝ)*k)/(N:ℝ) ≤ 1+(k:ℝ)*h/(N:ℝ) := by
    rw [Nat.cast_sub (by omega)] at hfrac
    push_cast at hfrac
    rw [sub_div, mul_div_cancel_left₀ _ hn.ne']
    exact hfrac
  have hfinal := hB.trans hb
  have hpow : (0:ℝ) < (2:ℝ)^k := by positivity
  exact (not_le_of_gt htail) ((div_le_iff₀ hpow).mp hfinal)

end ConditionalRefutation
