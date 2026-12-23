import TwoCount
import FreezeBudget
import ProbabilityAudit

namespace TwoBudget
open StarGroups

abbrev Edges {N k h : ℕ} := Label N k h → Bool

noncomputable def hits {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h)) (ij : Fin N × Fin k) (q : Bool) : ℕ :=
  (Finset.univ.filter fun u : Fin h => c (.inr (ij,u)) = q).card

theorem hits_sum {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h)) (ij : Fin N × Fin k) :
    hits c ij true + hits c ij false = h := by
  have H := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin h)))
    (p := fun u => c (.inr (ij,u)) = true)
  simpa [hits, Bool.not_eq_true] using H

noncomputable def bias {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h)) (i : Fin N) (j : Fin k) : ℝ :=
  (if c (.inl (i,j)) then 1 else -1) * (2 * (hits c (i,j) true : ℝ) / h - 1)

theorem bias_abs_le_one {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h))
    (i : Fin N) (j : Fin k) (hh : 0 < h) : |bias c i j| ≤ 1 := by
  have hn : (0:ℝ) < h := by exact_mod_cast hh
  have ht : (hits c (i,j) true : ℝ) ≤ h := by
    exact_mod_cast (show hits c (i,j) true ≤ h by
      have hx := hits_sum c (i,j)
      omega)
  have hnon : (0:ℝ) ≤ hits c (i,j) true := by positivity
  have hlow : (0:ℝ) ≤ 2 * (hits c (i,j) true : ℝ) / h := by positivity
  have hupp : 2 * (hits c (i,j) true : ℝ) / h ≤ 2 := (div_le_iff₀ hn).mpr (by linarith)
  unfold bias
  cases c (.inl (i,j)) <;> simp only [Bool.false_eq_true, ite_false, ite_true, abs_mul, abs_neg, abs_one, one_mul] <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private noncomputable def pairs (h : ℕ) := (Finset.univ : Finset (Fin h)).offDiag

private theorem matching_pairs {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h)) (ij : Fin N × Fin k)
    (q : Bool) : (∑ uv ∈ pairs h, if hitPair c q (fun _ => uv.1) (fun _ => uv.2) ij then (1:ℝ) else 0) =
      (hits c ij q : ℝ) * (hits c ij q - 1) := by
  classical
  rw [Finset.sum_boole]
  have he : ((pairs h).filter (fun uv => hitPair c q (fun _ => uv.1) (fun _ => uv.2) ij)) =
      ((Finset.univ : Finset (Fin h)).filter (fun u => c (.inr (ij,u)) = q)).offDiag := by
    ext uv
    rw [Finset.mem_filter, Finset.mem_offDiag]
    simp only [pairs, Finset.mem_offDiag, Finset.mem_filter, Finset.mem_univ, true_and, hitPair]
    tauto
  rw [he, Finset.offDiag_card]
  change ((hits c ij q * hits c ij q - hits c ij q : ℕ) : ℝ) = _
  rw [Nat.cast_sub (by nlinarith [Nat.zero_le (hits c ij q)]), Nat.cast_mul]
  ring

/-- Pointwise budget for every monochromatic induced subset in the exact frozen encoding. -/
def HasCap {N k h n : ℕ} (e : Vertex N k h ≃ Fin n) (c : Edges (N:=N) (k:=k) (h:=h)) (cap : ℕ) : Prop :=
  ∀ S : Finset (Vertex N k h), ∀ q : Bool, (∀ a, active S a → c a = q) →
    (edgesInside (edgeSet e) (S.map e.toEmbedding)).card ≤ cap

theorem hasCap_of_good {N k h n m : ℕ} (e : Vertex N k h ≃ Fin n)
    (color : Fin n × Fin n → Bool) (good : GoodFrozen (edgeSet e) m color) :
    HasCap e (color ∘ store e) (m-1) := by
  intro S q hmono
  exact Nat.le_sub_one_of_lt (mono_budget e color good S q hmono)

/-- Sum the two-color two-draw test using the same ordered pair in every group.
Only the uniform distinct-pair marginal in each group is needed. -/
theorem pair_total_le {N k h n : ℕ} (e : Vertex N k h ≃ Fin n)
    (c : Edges (N:=N) (k:=k) (h:=h)) (b : ℕ) (hc : HasCap e c b) :
    (∑ ij : Fin N × Fin k, ∑ q : Bool, (hits c ij q : ℝ) * (hits c ij q - 1)) ≤
      (b : ℝ) * (pairs h).card := by
  classical
  have sample (q : Bool) (uv : Fin h × Fin h) (huv : uv ∈ pairs h) :
      2 * (∑ ij : Fin N × Fin k, if hitPair c q (fun _ => uv.1) (fun _ => uv.2) ij then (1:ℝ) else 0) ≤ b := by
    have hne : uv.1 ≠ uv.2 := (Finset.mem_offDiag.mp huv).2.2
    rw [Finset.sum_boole]
    exact_mod_cast ((two_count e c q (fun _ => uv.1) (fun _ => uv.2) (fun _ => hne)).symm ▸
      hc _ q (twoDraw_mono c q _ _))
  have hq (q : Bool) :
      2 * (∑ uv ∈ pairs h, ∑ ij : Fin N × Fin k, if hitPair c q (fun _ => uv.1) (fun _ => uv.2) ij then (1:ℝ) else 0) ≤
        (pairs h).card * (b:ℝ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun uv huv => sample q uv huv
  rw [Finset.sum_comm]
  simp_rw [← matching_pairs]
  calc
    _ = ∑ q : Bool, ∑ uv ∈ pairs h, ∑ ij : Fin N × Fin k,
          if hitPair c q (fun _ => uv.1) (fun _ => uv.2) ij then (1:ℝ) else 0 :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ ≤ _ := by
      rw [Fintype.sum_bool]
      have hf := hq false
      have ht := hq true
      linarith

/-- The cardinality of the distinct ordered draws, evaluated as a real number. -/
theorem card_pairs (h : ℕ) (hh : 0 < h) : ((pairs h).card : ℝ) = h*(h-1) := by
  unfold pairs
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hx : h ≤ h*h := by nlinarith
  rw [Nat.cast_sub hx, Nat.cast_mul]
  ring

private theorem squared_bias {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h))
    (i : Fin N) (j : Fin k) : (bias c i j)^2 = (2 * (hits c (i,j) true : ℝ) / h - 1)^2 := by
  unfold bias
  cases c (.inl (i,j)) <;> simp
  ring

/-- The off-diagonal pair calculation in terms of the signed bias. -/
theorem pair_cell_identity {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h))
    (hh : 0 < h) (i : Fin N) (j : Fin k) :
    (∑ q : Bool, (hits c (i,j) q : ℝ) * (hits c (i,j) q - 1)) =
      (h:ℝ) * (h-1)/2 + (h:ℝ)^2/2 * (bias c i j)^2 - (h:ℝ)/2 := by
  rw [squared_bias, Fintype.sum_bool]
  have ht : (hits c (i,j) true : ℝ) + (hits c (i,j) false : ℝ) = h := by exact_mod_cast hits_sum c (i,j)
  have hf : (hits c (i,j) false : ℝ) = h - (hits c (i,j) true : ℝ) := by linarith
  rw [hf]
  have hn : (h:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hh
  field_simp [hn]
  ring

/-- A monochromatic induced-edge budget controls the mean squared bias. -/
theorem mean_square_bound {N k h n : ℕ} (e : Vertex N k h ≃ Fin n)
    (c : Edges (N:=N) (k:=k) (h:=h)) (b : ℕ) (hN : 0 < N) (hh : 1 < h) (hc : HasCap e c b) :
    ((∑ i : Fin N, ∑ j : Fin k, (bias c i j)^2)/(N:ℝ)) ≤
      ((2 * (b:ℝ)/(N:ℝ)) - k)*(1-1/(h:ℝ)) + k/(h:ℝ) := by
  have hcap := pair_total_le e c b hc
  rw [card_pairs h (by omega), Fintype.sum_prod_type] at hcap
  simp_rw [pair_cell_identity c (by omega)] at hcap
  let D := ∑ i : Fin N, ∑ j : Fin k, (bias c i j)^2
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hcap
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcap
  change (N:ℝ)*((k:ℝ)*((h:ℝ)*(h-1)/2)) + (h:ℝ)^2/2*D - (N:ℝ)*((k:ℝ)*((h:ℝ)/2)) ≤ _ at hcap
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hh' : (0:ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hpos : (0:ℝ) < (h:ℝ)^2 * (N:ℝ) := by positivity
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  change (D/(N:ℝ))*_ ≤ _
  field_simp [hn.ne', hh'.ne']
  have hineq : (h:ℝ)^2/2*D ≤ (b:ℝ)*((h:ℝ)*((h:ℝ)-1)) -
      (N:ℝ)*((k:ℝ)*((h:ℝ)*((h:ℝ)-1)/2)) + (N:ℝ)*((k:ℝ)*((h:ℝ)/2)) := by linarith only [hcap]
  apply (mul_le_mul_iff_of_pos_left hh').mp
  nlinarith only [hineq]

/-- Cauchy–Schwarz across the full star-position count. -/
theorem mean_abs_sq_le {N k h : ℕ} (c : Edges (N:=N) (k:=k) (h:=h)) (hN : 0 < N) :
    ((∑ i : Fin N, ∑ j : Fin k, |bias c i j|)/(N:ℝ))^2 ≤
      (k:ℝ)*((∑ i : Fin N, ∑ j : Fin k, (bias c i j)^2)/(N:ℝ)) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin k))
    (fun _ => (1:ℝ)) (fun ij => |bias c ij.1 ij.2|)
  simp only [one_mul, one_pow, sq_abs, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul] at hh
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hh
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  apply (mul_le_mul_iff_of_pos_right (sq_pos_of_pos hn)).mp
  field_simp [hn.ne']
  nlinarith only [hh]

end TwoBudget
